"""Select a small inconsistent set of interval tests for BF.Cert.blocked."""

from itertools import combinations, permutations, product

from check_windows import marked_ends, representative


def _wins(marks, exterior, before):
    """The strict crossing test, including the possibility of tied C contacts."""
    def earlier(x, y):
        if x in exterior and y in exterior:
            return (exterior[y], exterior[x]) in before  # tour traverses C backwards
        return x < y

    def crosses(i, j):
        x, y = marks[i]

        def inside(t):
            return (earlier(x, t) and earlier(t, y)) or (earlier(y, t) and earlier(t, x))

        u, v = marks[j]
        return inside(u) != inside(v)

    if not marks:
        return True
    if len(marks) == 2:
        return crosses(0, 1)
    x = crosses(0, 1) and crosses(2, 3)
    y = crosses(0, 2) and crosses(1, 3)
    z = crosses(0, 3) and crosses(1, 2)
    return x != y or y != z


def _choices(marks, exterior, ties):
    for order in permutations(exterior.values()):
        edges = frozenset(combinations(order, 2))
        # Lean may drop any subset of the comparisons across an even gap.
        optional = edges & ties
        for size in range(len(optional) + 1):
            for drop in combinations(optional, size):
                before = edges.difference(drop) if drop else edges
                if not _wins(marks, exterior, before):
                    yield before


def _inconsistent(rules):
    before = set()
    while True:
        size = len(before)
        for _, choices in rules:
            opposite = {(y, x) for x, y in before}
            possible = [c for c in choices if c.isdisjoint(opposite)]
            if not possible:
                return True
            before.update(frozenset.intersection(*possible))
        if len(before) == size:
            return False
        for v in {x for edge in before for x in edge}:
            lower = {x for x, y in before if y == v}
            upper = {y for x, y in before if x == v}
            if lower & upper:
                return True
            before.update(product(lower, upper))


def conflict(state) -> int:
    """Pack the chosen tests low-to-high in six-bit fields (up to 32 tests)."""
    order, gaps = state
    k = len(order)
    d, where = representative(state)
    n = len(d)
    ties = set()
    for x, gap in zip(order, gaps):
        if gap == 2:
            # In the representative, a nonunit even gap has length four.
            p, r = where[x] + 1, where[x] + 3
            ties.update(((p, r), (r, p)))

    tests = []
    for index, step in enumerate((1, 3, 5, 7)):
        for a in range(k - step):
            ends = marked_ends(d, where, a, a + step)
            exterior = {t: (a - t) % n for t, _ in ends if a < t <= a + n - k}
            marks = [[] for _ in range(4)]
            for t, corner in ends:
                marks[corner].append(t)
            marks = [pair for pair in marks if pair]
            code = 16 * index + a + 1
            tests.append((len(exterior), len(marks), code, marks, exterior))

    # Prefer few exterior contacts: enumerating their orders dominates kernel time.
    rules = []
    for count, _, code, marks, exterior in sorted(tests):
        choices = list(_choices(marks, exterior, ties))
        if not choices:
            return code
        if count >= 2:
            rules.append((code, choices))
    if not _inconsistent(rules):
        raise ValueError(f'no interval conflict for {state}')
    for i in reversed(range(len(rules))):
        smaller = rules[:i] + rules[i + 1:]
        if _inconsistent(smaller):
            rules = smaller
    return sum(code << (6 * i) for i, (code, _) in enumerate(rules))
