// diff-speed-01-run-20261126: a faster drop-in for makefun-diff 1.0.0.
//
// run(input) returns make.fun's own patch of { old, new } as one string,
// byte for byte the same as makefun-diff 1.0.0 returns for that input.
// The rule, in short:
//   * a text is cut after every "\n" (the only separator); a last line
//     without "\n" is a line too, and two lines are equal only when their
//     code units match, trailing "\n" included;
//   * the common prefix of lines is kept, then the common suffix of what
//     is left; between them Myers's greedy search runs, keeping on each
//     diagonal the path that reaches furthest into the old text, taking
//     the deletion when a deletion and an insertion reach the same point,
//     never stepping past either text's end, pruning no edge diagonal,
//     and following every run of equal lines as far as it goes; the first
//     path to reach both ends is the edit script;
//   * the patch is headed "makefun-diff/1 old=N new=M hunks=H deleted=D
//     inserted=I", then one hunk per group of change runs at most six kept
//     lines apart, each hunk showing up to three kept lines around every
//     change, deletions before insertions, and a line with no trailing
//     newline written with one and followed by a line "%".
//
// Speed comes from comparing integer line ids instead of strings, typed
// arrays for the search, and building the patch text in one join. No
// third-party code is used here: the search below is written from the
// rule above, not copied from any diff library.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

/** The patch's first word. */
const FORMAT = 'makefun-diff/1';

/** Cut a text after every "\n"; a last line keeps no "\n" when the text has none. */
function splitLines(text) {
  const lines = [];
  let start = 0;
  for (;;) {
    const cut = text.indexOf('\n', start);
    if (cut === -1) {
      if (start < text.length) lines.push(text.slice(start));
      return lines;
    }
    lines.push(text.slice(start, cut + 1));
    start = cut + 1;
  }
}

/** Replace each line by its integer id, shared across both texts. */
function toIds(lines, idOf) {
  const ids = new Int32Array(lines.length);
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    let id = idOf.get(line);
    if (id === undefined) {
      id = idOf.size;
      idOf.set(line, id);
    }
    ids[i] = id;
  }
  return ids;
}

/**
 * The edit script's runs for the two middle slices, as { kind, count } in
 * order. Myers's greedy search, run on integer line ids: at depth d and
 * diagonal k = x - y, the furthest x a path of d edits reaches is either
 * one old line past the depth d - 1 point on diagonal k - 1 (a deletion)
 * or the depth d - 1 point on diagonal k + 1 (an insertion), whichever
 * lies further into the old text, and the deletion when both reach the
 * same point; a step past either text's end is no candidate, no edge
 * diagonal is pruned, and from each step the path follows every line
 * equal in both as far as it goes. Every depth's furthest-x row is kept,
 * so the script is rebuilt afterwards by redoing, from the ends, the
 * choice the forward pass made at each depth.
 *
 * The rows live in one flat buffer, row d starting at d * (d + 1) / 2
 * and holding d + 1 slots, one per diagonal k = -d, -d + 2, ..., d, at
 * slot (k + d) / 2. The buffer is kept between cases and grown as
 * needed, so later cases do not allocate again.
 */
let histBuf = new Int32Array(1 << 20);

/** Make room for row d (and its d + 1 slots) in the flat row store. */
function histEnsure(d) {
  const need = (d * (d + 1)) / 2 + d + 1;
  if (histBuf.length < need) {
    let cap = histBuf.length;
    while (cap < need) cap *= 2;
    const next = new Int32Array(cap);
    next.set(histBuf);
    histBuf = next;
  }
}

function myersRuns(a, b) {
  const N = a.length;
  const M = b.length;
  // Depth 0: the snake from the start, before any edit.
  histEnsure(0);
  let x = 0;
  let y = 0;
  while (x < N && y < M && a[x] === b[y]) {
    x++;
    y++;
  }
  histBuf[0] = x;
  if (x === N && y === M) return [{ kind: KEEP, count: N }];

  let depth = -1;
  for (let d = 1; d <= N + M; d++) {
    histEnsure(d);
    const basePrev = ((d - 1) * d) / 2;
    const baseCur = (d * (d + 1)) / 2;
    // Diagonals k = -d, -d + 2, ..., d. The deletion's source is the
    // previous depth's diagonal k - 1, the insertion's diagonal k + 1;
    // their slots in the flat store sit at pDel and pIns, both stepping
    // by 1, and the slot of k in this row sits at pCur.
    let pDel = basePrev - 1; // slot of k - 1 (k = -d has none)
    let pIns = basePrev; // slot of k + 1
    let pCur = baseCur; // slot of k
    let done = false;
    for (let k = -d; k <= d; k += 2) {
      let delX = -1;
      let insX = -1;
      if (pDel >= basePrev) {
        const pv = histBuf[pDel];
        if (pv >= 0 && pv < N) delX = pv + 1;
      }
      if (pIns < basePrev + d) {
        const pv = histBuf[pIns];
        if (pv >= 0 && pv - (k + 1) < M) insX = pv;
      }
      let nx = -1;
      if (delX >= 0 && (insX < 0 || delX >= insX)) nx = delX;
      else if (insX >= 0) nx = insX;
      if (nx >= 0) {
        let ny = nx - k;
        while (nx < N && ny < M && a[nx] === b[ny]) {
          nx++;
          ny++;
        }
        histBuf[pCur] = nx;
        if (nx === N && ny === M) {
          depth = d;
          done = true;
          break;
        }
      } else {
        histBuf[pCur] = -1;
      }
      pDel++;
      pIns++;
      pCur++;
    }
    if (done) break;
  }
  if (depth < 0) throw new Error('makefun-diff: the search ended without reaching both ends');

  // Walk the search backwards from the ends, redoing at each depth the
  // choice the forward pass made, so the snake each step took is exact.
  const ops = [];
  let bx = N;
  let by = M;
  for (let d = depth; d >= 1; d--) {
    const k = bx - by;
    const basePrev = ((d - 1) * d) / 2;
    let delX = -1;
    let insX = -1;
    if (k > -d) {
      const v = histBuf[basePrev + (k + d - 2) / 2];
      if (v >= 0 && v < N) delX = v + 1;
    }
    if (k < d) {
      const v = histBuf[basePrev + (k + d) / 2];
      if (v >= 0 && v - (k + 1) < M) insX = v;
    }
    if (delX >= 0 && (insX < 0 || delX >= insX)) {
      const px = delX - 1;
      const py = px - (k - 1);
      for (let t = 0; t < bx - px - 1; t++) ops.push(KEEP);
      ops.push(DELETE);
      bx = px;
      by = py;
    } else if (insX >= 0) {
      const px = insX;
      const py = px - (k + 1);
      for (let t = 0; t < by - py - 1; t++) ops.push(KEEP);
      ops.push(INSERT);
      bx = px;
      by = py;
    } else {
      throw new Error('makefun-diff: backtrack reached an unreachable diagonal');
    }
  }
  for (let t = 0; t < bx; t++) ops.push(KEEP);

  const runs = [];
  for (let i = ops.length - 1; i >= 0; i--) {
    const kind = ops[i];
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count++;
    else runs.push({ kind, count: 1 });
  }
  return runs;
}

/** One patch line: its op, the line, and "%" on a line of its own when it had no newline. */
function pushLine(out, op, line) {
  out.push(op, line);
  if (line.charCodeAt(line.length - 1) !== 10) out.push('\n%\n');
}

/** make.fun's own patch of input.old into input.new. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const oldText = input.old;
  const newText = input.new;
  if (oldText === newText) {
    // Identical texts are the first line alone.
    let lines = 0;
    for (let i = oldText.indexOf('\n'); i !== -1; i = oldText.indexOf('\n', i + 1)) lines++;
    if (oldText.length > 0 && oldText.charCodeAt(oldText.length - 1) !== 10) lines++;
    return `${FORMAT} old=${lines} new=${lines} hunks=0 deleted=0 inserted=0\n`;
  }
  const idOf = new Map();
  const oldLines = splitLines(oldText);
  const newLines = splitLines(newText);
  const a = toIds(oldLines, idOf);
  const b = toIds(newLines, idOf);
  const n = a.length;
  const m = b.length;
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const midA = a.subarray(prefix, n - suffix);
  const midB = b.subarray(prefix, m - suffix);
  let midRuns;
  if (midA.length === 0 && midB.length === 0) midRuns = [];
  else if (midA.length === 0) midRuns = [{ kind: INSERT, count: midB.length }];
  else if (midB.length === 0) midRuns = [{ kind: DELETE, count: midA.length }];
  else midRuns = myersRuns(midA, midB);
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  for (const r of midRuns) runs.push(r);
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) pushLine(out, '=', oldLines[at]);
      for (let i = 0; i < c.dels; i++) pushLine(out, '-', oldLines[c.o + i]);
      for (let i = 0; i < c.ins; i++) pushLine(out, '+', newLines[c.p + i]);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) pushLine(out, '=', oldLines[at]);
  }
  return out.join('');
}
