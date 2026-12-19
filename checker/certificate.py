"""Generate BF/Certificate.lean. Run with python3 -B checker/certificate.py.

This is untrusted search, not a proof oracle. Every move out of every row
of a reachable table must be accounted for by the kernel checker in BF/Slide.
Both D orientations are kept; the normalized calculation is check_windows.py.
"""
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import cmp_to_key
from pathlib import Path

from check_windows import survives


def tag(code, x, y):
    if x == y:
        return 0
    if x > y:
        return 5 - tag(code, y, x)
    return (code >> (3 * (10*x + y-x-1))) & 7


def join(k, left, right, t):
    return left % (1 << 30) + (t << (3*(k-1))) + (right << 30)


def recover(k, code):
    """Return a state or a triple witnessing a failed shape condition."""
    g = [[tag(code, x, y) for y in range(k)] for x in range(k)]

    def around(x, y, z):
        return y != z and (g[x][y] ^ g[y][z] ^ g[x][z]) % 2 == 0

    for x in range(k):
        for y in range(k):
            if g[x][y] == 1:
                for z in range(k):
                    if x != z and around(x, z, y):
                        return 2 + 8*(x + 16*y + 256*z)
    order = sorted(range(k), key=cmp_to_key(lambda x, y: -1 if around(0, x, y) else 1))
    for i, x in enumerate(order):
        for z in order[i+1:]:
            if not around(0, x, z):
                for y in order:
                    if around(0, x, y) and around(0, y, z):
                        return 3 + 8*(x + 16*y + 256*z)
                raise ValueError('nontransitive tournament without a directed triangle')
    gaps = tuple(2 if g[x][y] == 4 else g[x][y]
                 for x, y in zip(order, order[1:] + order[:1]))
    return tuple(order), gaps


def potentials(count, arrows):
    """Kosaraju numbering: strict increase off a strongly connected component."""
    fwd = [[] for _ in range(count)]
    rev = [[] for _ in range(count)]
    for i, j in arrows:
        fwd[i].append(j)
        rev[j].append(i)
    finish = []
    weight = [-1] * count

    def visit(i):
        if weight[i] == -1:
            weight[i] = -2
            for j in fwd[i]:
                visit(j)
            finish.append(i)

    def assign(i, value):
        if weight[i] == -2:
            weight[i] = value
            for j in rev[i]:
                assign(j, value)

    for i in range(count):
        visit(i)
    for value, i in enumerate(reversed(finish)):
        assign(i, value)
    return weight


def moves(k, rows):
    sources = [src for _, src, _ in rows]
    for i, (left, _, dst) in enumerate(rows):
        for j in range(bisect_left(sources, dst), bisect_right(sources, dst)):
            for t in range(1, 5):
                yield i, j, join(k, left, rows[j][0], t)


def pack(rows, k, weights):
    assert len(rows) < 1024
    sources = [src for _, src, _ in rows]
    data = 0
    for i, (board, src, dst) in enumerate(rows):
        lo, hi = bisect_left(sources, dst), bisect_right(sources, dst)
        missing = next(x for x in range(k) if all(tag(board, x, y) != 1 for y in range(k)))
        fields = src, dst, weights[i], lo, hi, missing
        assert board < 1 << 330
        record = board + (sum(v << (10*b) for b, v in enumerate(fields)) << 330)
        data |= record << (384*i)
    return data


def stage(k, rows):
    from hints import conflict
    bad, good = {}, []
    for i, j, code in moves(k, rows):
        state = recover(k+1, code)
        if isinstance(state, int) or not survives(state):
            bad[code] = state
        else:
            good.append((code, i, j))
    weights = potentials(len(rows), [(i, j) for _, i, j in good])
    new = [(c, i, j) for c, i, j in good if weights[i] == weights[j]]
    retained = {c: u for u, (c, _, _) in enumerate(new)}
    payload = [[] for _ in rows]
    for i, j, code in moves(k, rows):
        if weights[i] < weights[j]:
            h = 1
        elif code in retained:
            h = 8*retained[code]
        else:
            why = bad[code]
            h = why if isinstance(why, int) else 4 + 8*conflict(why)
        payload[i].append(h)
    print(k, len(rows), 'rows;', Counter(v % 8 for vs in payload for v in vs))
    return pack(rows, k, weights), payload, new


def combine(lemmas):
    if len(lemmas) == 1:
        return lemmas[0]
    m = len(lemmas)//2
    return f'(Rows.append {combine(lemmas[:m])} {combine(lemmas[m:])})'


def emit_checks(k, payload):
    def pack_row(vals):
        assert all(0 <= v < (1 << 196) for v in vals)
        return hex(sum(v << (196*i) for i, v in enumerate(vals)))

    names, cost, start = [], 0, 0
    for i, row in enumerate(payload):
        cost += 1 + sum(5 if v % 8 == 4 else 0 for v in row)
        if cost < 34 and i+1 < len(payload):
            continue
        name = f'rows{k}_{start}'
        hs = ',\n    '.join(map(pack_row, payload[start:i+1]))
        names.append(name)
        yield (f'private theorem {name} : Rows {k} t{k} t{k+1} {start} {i+1} :=\n'
               f'  Rows.of_check [\n    {hs}] (by decide +kernel)\n')
        start, cost = i+1, 0
    yield f'theorem layer{k} : Layer {k} t{k} t{k+1} :=\n  {combine(names)}\n'


def generate():
    rows = [(2, 0, 0), (3, 0, 0)]
    yield 'import BF.Slide\n\n/- Generated by checker/certificate.py. The kernel checks each block. -/\nnamespace BF.Cert\nset_option maxHeartbeats 30000000\n'
    checks = {}
    for k in range(2, 11):
        size = len(rows)
        data, checks[k], rows = stage(k, rows)
        yield f'def t{k} : Table := ⟨{size}, {hex(data)}⟩\n'
    yield f'def t11 : Table := ⟨{len(rows)}, {hex(pack(rows, 11, [0]*len(rows)))}⟩\n'
    yield 'theorem seed : Initial t2 := by decide +kernel\n'
    for k, payload in checks.items():
        yield from emit_checks(k, payload)
    yield 'theorem terminal : Final t11 := by decide +kernel\n\nend BF.Cert'


if __name__ == '__main__':
    path = Path(__file__).resolve().parents[1] / 'BF' / 'Certificate.lean'
    path.write_text('\n'.join(generate()) + '\n')
