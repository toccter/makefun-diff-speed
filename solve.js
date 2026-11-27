// Faster drop-in for makefun-diff 1.0.0: same answers, same tie-breaks, no allocations in the search.
// Strategy: intern lines to integer ids, run Myers's greedy search on Int32Array V-snapshots
// (one snapshot per d, kept for backtracking), then rebuild the patch exactly like the reference.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const parts = text.split('\n');
  const lines = new Array(parts.length);
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines[i] = parts[i] + '\n';
  if (parts[last] !== '') lines[last] = parts[last];
  else lines.length = last;
  return lines;
}

/**
 * The runs of the edit script of the middle region A[a0..a1) into B[b0..b1):
 * [{ kind, count }], in order, following the reference's greedy rule exactly:
 * common prefix, then common suffix, then Myers's greedy search where, on each
 * diagonal, the path reaching furthest into the old text wins, deletion on a tie,
 * never moving past either text's end, no edge pruning, snakes followed to the end.
 */
function editRuns(A, B, a0, a1, b0, b1) {
  const n = a1 - a0;
  const m = b1 - b0;
  if (n === 0 && m === 0) return [];
  // A and B are padded with distinct sentinels past their ends (-1 / -2, never a
  // real line id), so a snake's equality test alone stops it at either end.
  // Vs[d] is the V snapshot after d edits: index k + d holds oldPos (last old line
  // consumed, -1 for none) on diagonal k, or -2 when that diagonal was not reached.
  const Vs = [];
  // d = 0: the initial snake from (-1, -1).
  let v0 = new Int32Array(1);
  let x = -1;
  let y = -1;
  while (A[a0 + x + 1] === B[b0 + y + 1]) { x++; y++; }
  v0[0] = x;
  Vs.push(v0);
  if (x + 1 >= n && y + 1 >= m) return [];
  let D = -1;
  let kEnd = 0;
  const maxD = n + m;
  outer: for (let d = 1; d <= maxD; d++) {
    const V = new Int32Array(2 * d + 1);
    const Vp = Vs[d - 1];
    for (let k = -d; k <= d; k += 2) {
      // Deletion source: diagonal k-1 at d-1, stored at index (k-1)+(d-1) = k+d-2.
      // Insertion source: diagonal k+1 at d-1, stored at index (k+1)+(d-1) = k+d.
      const rem = k > -d ? Vp[k + d - 2] : -2;
      const add = k < d ? Vp[k + d] : -2;
      const canRemove = rem !== -2 && rem + 1 < n;
      const canAdd = add !== -2 && add - k < m;
      if (!canRemove && !canAdd) { V[k + d] = -2; continue; }
      const byDeletion = canRemove ? rem + 1 : -2;
      const byInsertion = canAdd ? add : -2;
      // Deletion wins ties (byDeletion >= byInsertion).
      let xx = byDeletion >= byInsertion ? byDeletion : byInsertion;
      let yy = xx - k;
      while (A[a0 + xx + 1] === B[b0 + yy + 1]) { xx++; yy++; }
      V[k + d] = xx;
      if (xx + 1 >= n && yy + 1 >= m) { D = d; kEnd = k; Vs.push(V); break outer; }
    }
    Vs.push(V);
  }
  if (D < 0) throw new Error('makefun-diff: the search ended without reaching both ends');
  // Backtrack from (D, kEnd), mirroring the forward rule at every step.
  const ops = [];
  let k = kEnd;
  x = Vs[D][k + D];
  y = x - k;
  for (let d = D; d > 0; d--) {
    const Vp = Vs[d - 1];
    const rem = k > -d ? Vp[k + d - 2] : -2;
    const add = k < d ? Vp[k + d] : -2;
    const canRemove = rem !== -2 && rem + 1 < n;
    const canAdd = add !== -2 && add - k < m;
    const byDeletion = canRemove ? rem + 1 : -2;
    const byInsertion = canAdd ? add : -2;
    const isDel = byDeletion >= byInsertion;
    const preX = isDel ? byDeletion : byInsertion;
    const keep = x - preX;
    if (keep > 0) ops.push({ kind: KEEP, count: keep });
    if (isDel) {
      ops.push({ kind: DELETE, count: 1 });
      x = rem;
      y = rem - (k - 1);
      k = k - 1;
    } else {
      ops.push({ kind: INSERT, count: 1 });
      x = add;
      y = add - (k + 1);
      k = k + 1;
    }
  }
  // The initial snake, from (-1, -1) to (x, y).
  if (x + 1 > 0) ops.push({ kind: KEEP, count: x + 1 });
  ops.reverse();
  // Merge adjacent runs of the same kind.
  const runs = [];
  for (const op of ops) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === op.kind) last.count += op.count;
    else runs.push({ kind: op.kind, count: op.count });
  }
  return runs;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** makefun-diff 1.0.0's answer for one case's input, computed faster. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const aLines = tokenize(input.old);
  const bLines = tokenize(input.new);
  // Intern lines to integer ids so the search compares ints, not strings.
  const ids = new Map();
  const table = [];
  const A = new Int32Array(aLines.length);
  for (let i = 0; i < aLines.length; i++) {
    let id = ids.get(aLines[i]);
    if (id === undefined) { id = table.length; ids.set(aLines[i], id); table.push(aLines[i]); }
    A[i] = id;
  }
  const B = new Int32Array(bLines.length);
  for (let i = 0; i < bLines.length; i++) {
    let id = ids.get(bLines[i]);
    if (id === undefined) { id = table.length; ids.set(bLines[i], id); table.push(bLines[i]); }
    B[i] = id;
  }
  const n = A.length;
  const m = B.length;
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  // Padded copies for the search: a sentinel past each middle region's end (-1
  // for old, -2 for new, never a real line id), so the snake needs no bounds check.
  const Ap = new Int32Array(n + 1);
  Ap.set(A);
  const Bp = new Int32Array(m + 1);
  Bp.set(B);
  Ap[n - suffix] = -1;
  Bp[m - suffix] = -2;
  const midRuns = editRuns(Ap, Bp, prefix, n - suffix, prefix, m - suffix);
  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  };
  pushRun(KEEP, prefix);
  for (const r of midRuns) pushRun(r.kind, r.count);
  pushRun(KEEP, suffix);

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

  // The hunks: change runs at most 2 * 3 kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * 3) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - 3);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(3, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', table[A[at]]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', table[A[c.o + i]]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', table[B[c.p + i]]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', table[A[at]]));
  }
  return out.join('');
}
