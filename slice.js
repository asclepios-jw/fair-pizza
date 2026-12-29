// 반지름 1인 원판을 칼선으로 나눠 넓이와 토핑 종류마다의 양을 함께 맞춘다. 몫 W는 사람마다 다를 수 있다(합이 1)
var SLICE_FN = function (g) { // 함수째 글자로 바꿔 작업자(Worker)에서도 돌린다
  const TAU = Math.PI * 2, BINS = 720, mod = x => ((x % TAU) + TAU) % TAU, sq = r => r.reduce((a, b) => a + b * b, 0), even = n => Array(n).fill(1 / n);
  // 원판을 고르게 덮는 점들. f(x, y)는 종류마다의 양(숫자 하나나 배열)
  function sample(f, G = 150, box = false) { const x = [], y = [], L = []; for (let j = 0; j < G; j++) for (let i = 0; i < G; i++) { const u = (i + .5) / G * 2 - 1, v = (j + .5) / G * 2 - 1; if (box || u * u + v * v < 1) { x.push(u); y.push(v); const t = f(u, v); (Array.isArray(t) ? t : [t]).forEach((q, k) => (L[k] ??= []).push(q)); } } const ts = L.map(l => Float64Array.from(l)), sums = ts.map(t => t.reduce((a, b) => a + b, 0)); return { x: Float64Array.from(x), y: Float64Array.from(y), n: x.length, ts, sums, sum: sums.reduce((a, b) => a + b, 0) }; }
  // 점 p에서 본 각도 0부터의 누적량. C[0]은 넓이, C[k+1]은 k번째 토핑. 없는 토핑은 null
  function sweep(D, p) { const k = BINS / TAU, bin = new Uint16Array(D.n), C = [new Float64Array(BINS + 1), ...D.ts.map((t, i) => D.sums[i] > 0 ? new Float64Array(BINS + 1) : null)]; for (let i = 0; i < D.n; i++) { const b = Math.floor(mod(Math.atan2(D.y[i] - p[1], D.x[i] - p[0])) * k); bin[i] = b >= BINS ? 0 : b; C[0][bin[i] + 1]++; } D.ts.forEach((t, j) => { const c = C[j + 1]; if (c) for (let i = 0; i < D.n; i++) c[bin[i] + 1] += t[i]; }); C.forEach((c, j) => { if (!c) return; const s = j ? D.sums[j - 1] : D.n; for (let i = 1; i <= BINS; i++) c[i] = c[i] / s + c[i - 1]; }); return C; }
  const at = (C, a) => { const q = mod(a) / TAU * BINS, i = Math.min(BINS - 1, Math.floor(q)); return C[i] + (C[i + 1] - C[i]) * (q - i); }, part = (C, a, b) => { const v = at(C, b) - at(C, a); return v < 0 ? v + 1 : v; };
  // 조각마다 [넓이, 토핑1, 토핑2 …]의 몫
  const slices = (S, cuts) => cuts.map((a, i) => S.map(c => c ? part(c, a, cuts[(i + 1) % cuts.length]) : null)), add = (a, b) => a.map((v, i) => v === null ? null : v + b[i]);
  const off = (s, w, n) => s.map(v => v === null ? 0 : (v - w) * n), view = a => ({ area: a[0], tops: a.slice(1), top: a[1] ?? 0 });
  function solve(A, b) { const n = b.length, M = A.map((r, i) => [...r, b[i]]); for (let i = 0; i < n; i++) { let k = i; for (let j = i + 1; j < n; j++) if (Math.abs(M[j][i]) > Math.abs(M[k][i])) k = j; [M[i], M[k]] = [M[k], M[i]]; for (let j = i + 1; j < n; j++) { const f = M[j][i] / M[i][i]; for (let q = i; q <= n; q++) M[j][q] -= f * M[i][q]; } } const x = Array(n).fill(0); for (let i = n - 1; i >= 0; i--) { x[i] = M[i][n]; for (let j = i + 1; j < n; j++) x[i] -= M[i][j] * x[j]; x[i] /= M[i][i]; } return x; }
  // 중심점과 모든 각도를 한꺼번에 고친다(레벤버그-마쿼트). res(S, 각도들, 짝) → 나머지, again: 자리가 바뀔 때 짝을 다시 고른다
  function refine(D, s, res, okay, rmax, step, again) {
    let { p, L, S, P } = s, r = res(S, L, P), e = sq(r), lam = .01; const m = L.length, h = .02;
    for (let it = 0; it < 16 && e > 1e-5; it++) {
      const J = []; for (const [u, v] of [[h, 0], [0, h]]) { const a = res(sweep(D, [p[0] + u, p[1] + v]), L, P), b = res(sweep(D, [p[0] - u, p[1] - v]), L, P); J.push(a.map((x, i) => (x - b[i]) / (2 * h))); } for (let i = 0; i < m; i++) { const a = [...L], b = [...L]; a[i] += h; b[i] -= h; const x = res(S, a, P), y = res(S, b, P); J.push(x.map((q, k) => (q - y[k]) / (2 * h))); }
      const H = J.map(a => J.map(b => a.reduce((q, x, k) => q + x * b[k], 0))), G = J.map(a => -a.reduce((q, x, k) => q + x * r[k], 0)); let done = false;
      for (let k = 0; k < 5 && !done; k++) { const d = solve(H.map((q, i) => q.map((x, j) => i === j ? x * (1 + lam) + 1e-6 : x)), G), z = Math.min(1, step / Math.max(...d.map(Math.abs))), Q = [p[0] + d[0] * z, p[1] + d[1] * z], R = Math.hypot(...Q); if (R > rmax) { Q[0] *= rmax / R; Q[1] *= rmax / R; } const N = L.map((a, i) => a + d[i + 2] * z); if (okay(N)) { const S2 = sweep(D, Q), P2 = again ? again(S2, N) : P, r2 = res(S2, N, P2), e2 = sq(r2); if (e2 < e) { if (e - e2 < 1e-7) it = 99; [p, L, S, P, r, e] = [Q, N, S2, P2, r2, e2]; lam = Math.max(1e-5, lam / 5); done = true; continue; } } lam *= 6; } if (!done) break;
    } return { p, L, S, P, e };
  }
  // 두 사람이 똑같이, 토핑 한 종류면 곧은 칼선 하나. 넓이를 반으로 자르는 선을 돌리면 토핑도 반이 되는 곳이 있다(햄 샌드위치 정리)
  function two(D, j) {
    const t = D.ts[j], f = a => { const nx = -Math.sin(a), ny = Math.cos(a), v = Float64Array.from(D.x, (x, i) => x * nx + D.y[i] * ny), s = Float64Array.from(v).sort(), m = (s[(D.n >> 1) - 1] + s[D.n >> 1]) / 2; let q = 0; if (t) for (let i = 0; i < D.n; i++) if (v[i] > m) q += t[i]; return { a, m, top: t && D.sums[j] ? q / D.sums[j] : .5 }; };
    let l = f(0), best = l; const sg = Math.sign(l.top - .5); for (let i = 1; i <= 24 && sg; i++) { const r = f(Math.PI * i / 24); if (Math.abs(r.top - .5) < Math.abs(best.top - .5)) best = r; if (Math.sign(r.top - .5) !== sg) { let hi = r; for (let k = 0; k < 14; k++) { const q = f((l.a + hi.a) / 2); if (Math.abs(q.top - .5) < Math.abs(best.top - .5)) best = q; Math.sign(q.top - .5) === sg ? l = q : hi = q; } break; } l = r; }
    const p = [-Math.sin(best.a) * best.m, Math.cos(best.a) * best.m], cuts = [mod(best.a), mod(best.a + Math.PI)]; return { p, cuts, shares: slices(sweep(D, p), cuts).map(view) };
  }
  // 한 조각씩: 한 점에서 뻗는 칼선 n개
  function fair(D, n, W = even(n)) {
    if (n === 2 && live(D) < 2 && Math.abs(W[0] - .5) < 1e-9) return two(D, Math.max(0, D.sums.findIndex(s => s > 0)));
    const res = (S, L) => slices(S, L).flatMap((s, i) => off(s, W[i], n)), okay = L => L.every((a, i) => mod(L[(i + 1) % n] - a) > .15), seeds = [];
    for (const r of [0, .2, .42]) for (let k = 0; k < (r ? 6 : 1); k++) { const p = [r * Math.cos(k * TAU / 6), r * Math.sin(k * TAU / 6)], S = sweep(D, p); for (let q = 0; q < 4; q++) { const L = [TAU * q / 4 / n]; for (let i = 1; i < n; i++) { let lo = L[i - 1], hi = lo + TAU - .01; for (let z = 0; z < 22; z++) { const m = (lo + hi) / 2; part(S[0], L[i - 1], m) < W[i - 1] ? lo = m : hi = m; } L.push(hi); } seeds.push({ p, L, S, c: sq(res(S, L)) }); } }
    seeds.sort((a, b) => a.c - b.c); let top = null; for (const s of seeds.slice(0, 16)) { const r = refine(D, s, res, okay, .65, .35); if (!top || r.e < top.e) top = r; if (top.e < 2e-4) break; }
    const id = top.L.map((a, i) => [mod(a), i]).sort((a, b) => a[0] - b[0]), cuts = id.map(q => q[0]), sh = slices(top.S, cuts), same = W.every(w => Math.abs(w - W[0]) < 1e-9), who = id.map((q, i) => same ? i : q[1]); return { p: top.p, cuts, who, shares: who.map((_, w) => view(sh[who.indexOf(w)])) };
  }
  const live = D => D.sums.filter(s => s > 0).length;
  // 곧게 잘라 m조각씩: 한 점을 지나는 곧은 칼질 m·n/2번이면 m·n조각. P[i]는 i번째 사람의 조각들
  function group(sh, n, m, W) {
    const size = s => s.reduce((a, v, i) => a + (v ?? 0) * (i ? 1 : .5), 0), id = sh.map((_, i) => i).sort((a, b) => size(sh[b]) - size(sh[a])), P = Array.from({ length: n }, () => []), sum = p => p.reduce((a, k) => add(a, sh[k]), sh[0].map(v => v === null ? null : 0)), c = (s, w) => sq(off(s, W[w], n));
    for (const k of id) { let b = -1, v = -1e9; for (let w = 0; w < n; w++) if (P[w].length < m) { const q = W[w] * (sh[0].length * .75) - size(sum(P[w])); if (q > v) { v = q; b = w; } } P[b].push(k); } // 큰 조각부터 가장 모자란 사람에게
    const T = P.map(sum), e = T.map(c); for (let go = 0, moved = true; moved && go < 20; go++) { moved = false; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) for (let a = 0; a < m; a++) for (let b = 0; b < m; b++) { const x = P[i][a], y = P[j][b], u = T[i].map((v, k) => v === null ? null : v - sh[x][k] + sh[y][k]), v = T[j].map((v, k) => v === null ? null : v + sh[x][k] - sh[y][k]), q = c(u, i), r = c(v, j); if (q + r < e[i] + e[j] - 1e-12) { P[i][a] = y; P[j][b] = x; T[i] = u; T[j] = v; e[i] = q; e[j] = r; moved = true; } } }
    return { P, c: e.reduce((a, b) => a + b, 0) };
  }
  const rays2 = L => [...L, ...L.map(a => a + Math.PI)].map(mod).sort((a, b) => a - b);
  function straight(D, n, m = 2, W = even(n)) {
    const c = m * n / 2, tot = (sh, p) => p.slice(1).reduce((a, k) => add(a, sh[k]), sh[p[0]]), res = (S, L, P) => { const sh = slices(S, rays2(L)); return P.flatMap((p, w) => off(tot(sh, p), W[w], n)); }, okay = L => { const s = L.map(a => ((a % Math.PI) + Math.PI) % Math.PI).sort((a, b) => a - b); return s.every((a, i) => ((s[(i + 1) % c] - a) + (i === c - 1 ? Math.PI : 0)) > Math.min(.16, Math.PI / c * .45)); }, again = (S, L) => group(slices(S, rays2(L)), n, m, W).P, seeds = [];
    for (const r of [0, .16, .32]) for (let k = 0; k < (r ? 6 : 1); k++) { const p = [r * Math.cos(k * TAU / 6 + r), r * Math.sin(k * TAU / 6 + r)], S = sweep(D, p); for (let q = 0; q < 6; q++) { const L = Array.from({ length: c }, (_, i) => Math.PI * (i + q / 6) / c); seeds.push({ p, L, S, ...group(slices(S, rays2(L)), n, m, W) }); } }
    seeds.sort((a, b) => a.c - b.c); let top = null; for (const s of seeds.slice(0, 10)) { const r = refine(D, s, res, okay, .5, .25, again); if (!top || r.e < top.e) top = r; if (top.e < 2e-4) break; }
    const cuts = rays2(top.L), sh = slices(top.S, cuts), P = top.P.map(q => [...q].sort((a, b) => a - b)); if (W.every(w => Math.abs(w - W[0]) < 1e-9)) P.sort((a, b) => a[0] - b[0]); const who = Array(m * n); P.forEach((q, i) => q.forEach(k => who[k] = i)); return { p: top.p, cuts, who, pieces: sh.map(view), shares: P.map(p => view(tot(sh, p))) };
  }
  const double = (D, n, W) => straight(D, n, 2, W), finer = n => n > 4 ? 0 : n % 2 ? 4 : 3; // 더 잘게: 한 사람에 3조각(홀수 인원은 4조각), 네 명까지
  // 비스듬히 찍은 사진: 진짜 원판의 점을 사진 속 타원(단위원으로 편 것)의 점으로. 원은 원으로, 가운데는 c로 간다(사영변환)
  function lean(p, c) { const d = Math.hypot(...c); if (d < 1e-6) return p; const u = c[0] / d, v = c[1] / d, a = p[0] * u + p[1] * v, b = -p[0] * v + p[1] * u, w = 1 + d * a, x = (a + d) / w, y = b * Math.sqrt(1 - d * d) / w; return [x * u - y * v, x * v + y * u]; }
  // 네모(-1~1)를 사진 속 네 귀퉁이 q(왼쪽 위, 오른쪽 위, 오른쪽 아래, 왼쪽 아래)로 보내는 사영변환
  function quad(q) { const [A, B, C, D] = q, dx1 = B[0] - C[0], dx2 = D[0] - C[0], sx = A[0] - B[0] + C[0] - D[0], dy1 = B[1] - C[1], dy2 = D[1] - C[1], sy = A[1] - B[1] + C[1] - D[1], z = dx1 * dy2 - dx2 * dy1, g = (sx * dy2 - dx2 * sy) / z, h = (dx1 * sy - sx * dy1) / z, a = B[0] - A[0] + g * B[0], b = D[0] - A[0] + h * D[0], d = B[1] - A[1] + g * B[1], e = D[1] - A[1] + h * D[1]; return ([x, y]) => { const u = (x + 1) / 2, v = (y + 1) / 2, w = g * u + h * v + 1; return [(a * u + b * v + A[0]) / w, (d * u + e * v + A[1]) / w]; }; }
  // 자르는 안내: 칼질마다 두 끝의 자리. 둥글면 12시에서 시계 방향으로 둘레를 따라간 cm, 네모면 왼쪽 위 귀퉁이에서 시계 방향으로 간 cm. size: 지름 또는 [가로, 세로]
  function guide(r, size, box) { const [w, h] = box ? size : [size, size], along = q => { if (!box) return mod(Math.atan2(q[0], -q[1])) * size / 2; const x = (q[0] + 1) / 2 * w, y = (q[1] + 1) / 2 * h, e = 1e-6; return q[1] <= -1 + e ? x : q[0] >= 1 - e ? w + y : q[1] >= 1 - e ? w + h + (w - x) : 2 * w + h + (h - y); }, m = r.cuts.length, half = m / 2, st = r.cuts.every((a, i) => i >= half || Math.abs(r.cuts[i + half] - a - Math.PI) < 1e-6); return { at: [r.p[0] * w / 2, -r.p[1] * h / 2], round: box ? 2 * (w + h) : Math.PI * size, straight: m % 2 === 0 && st, cuts: (m % 2 === 0 && st ? r.cuts.slice(0, half).map((a, i) => [a, r.cuts[i + half]]) : r.cuts.map(a => [a])).map(p => p.map(a => along(edge(r.p, a, box))).sort((x, y) => x - y)).sort((x, y) => x[0] - y[0]) }; }
  // 평소처럼: 한가운데에서 같은 각도로
  function usual(D, n, a0 = -Math.PI / 2) { const cuts = Array.from({ length: n }, (_, i) => mod(a0 + TAU * i / n)).sort((a, b) => a - b); return { p: [0, 0], cuts, shares: slices(sweep(D, [0, 0]), cuts).map(view) }; }
  // 가장 많이 받은 몫과 가장 적게 받은 몫의 차이. 몫이 다르면 제 몫에서 벗어난 정도로 본다
  const gap = (r, k, W = even(r.shares.length)) => { const v = r.shares.map((s, i) => (k === 'area' ? s.area : s.tops[k === 'top' ? 0 : k] ?? 0) - W[i]); return Math.max(...v) - Math.min(...v); };
  // 칼선이 가장자리(둥글면 단위원, 네모면 ±1 네모)에 닿는 점
  const edge = (p, a, box) => { const c = Math.cos(a), s = Math.sin(a); if (box) { const r = Math.min(Math.abs(c) < 1e-12 ? 1e9 : ((c > 0 ? 1 : -1) - p[0]) / c, Math.abs(s) < 1e-12 ? 1e9 : ((s > 0 ? 1 : -1) - p[1]) / s); return [p[0] + r * c, p[1] + r * s]; } const b = p[0] * c + p[1] * s, r = -b + Math.sqrt(b * b + 1 - p[0] ** 2 - p[1] ** 2); return [p[0] + r * c, p[1] + r * s]; };
  const api = { quad, guide, lean, straight, finer, sample, double, fair, usual, gap, edge, mod, TAU }; if (typeof module !== 'undefined') module.exports = api; else g.SLICE = api;
};
SLICE_FN(typeof self !== 'undefined' ? self : this);
