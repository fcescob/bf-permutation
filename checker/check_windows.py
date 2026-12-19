"""Replay the window lemma: python3 checker/check_windows.py

No inputs or precomputed states.  A state consists of the names in cyclic
D order, starting at 0, and the types of their respective following gaps.
C order is numerical.  Both rows have odd length; 0 -> 1 is odd on D.
"""

from collections import Counter
from itertools import combinations, permutations, product


def gap(length):
    """One, positive even, or odd and at least three."""
    return 1 if length == 1 else 2 + length % 2


def extensions(state):
    order, gaps = state
    k = len(order)
    for i, old in enumerate(gaps):
        u, v = order[i], order[(i + 1) % k]
        for left, right in product((1, 2, 3), repeat=2):
            if gap(left + right) != old:
                continue
            if (u == k - 1 and left == 1) or (v == k - 1 and right == 1):
                continue  # common adjacency of k-1 and k
            yield (order[:i + 1] + (k,) + order[i + 1:],
                   gaps[:i] + (left, right) + gaps[i + 1:])


def suffix(state):
    """Delete 0, relabel, rotate, and restore the odd direction."""
    order, gaps = state
    order = tuple(x - 1 for x in order[1:])
    gaps = gaps[1:-1] + (gap(gaps[-1] + gaps[0]),)
    j = order.index(0)
    order, gaps = order[j:] + order[:j], gaps[j:] + gaps[:j]
    if sum(gaps[:order.index(1)]) % 2 == 0:
        order, gaps = order[:1] + order[:0:-1], gaps[::-1]
    return order, gaps


def representative(state):
    """Use lengths 1,4,3 so the two ends of a nonunit gap stay distinct."""
    order, gaps = state
    d = []
    label = len(order)
    for x, g in zip(order, gaps):
        d.append(x)
        size = 4 if g == 2 else g
        d.extend(range(label, label + size - 1))
        label += size - 1
    return d, {x: j for j, x in enumerate(d)}


def marked_ends(d, where, a, b):
    """Return (tour key, corner number) for both ends of each mark."""
    n = len(d)
    start = where[a]
    delta = (where[b] - start) % n
    sign = 1 if delta % 2 else -1
    dc, dd = b - a, (sign * delta) % n
    ends = []
    for corner, (on_c, i) in enumerate(((True, 0), (True, dc), (False, dd), (False, 0))):
        while True:
            # i measures distance from a in this row's odd-arc direction.
            i += 1 if i % 2 == 0 else -1
            if i == 0 or i == (dc if on_c else dd):
                break  # corner to corner: no mark
            if on_c:
                i = (sign * (where[(a + i) % n] - start)) % n
            else:
                i = (d[(start + sign * i) % n] - a) % n
            on_c = not on_c
            if i > (dc if on_c else dd):
                key = n - i if on_c else 2 * n + i - dd
                ends.extend(((corner * n, corner), (key, corner)))
                break
    return sorted(ends)


def passes(word):
    """Cyclic adjacency multiplicities, with loops excluded."""
    if not word:
        return True
    counts = Counter()
    for i, x in enumerate(word):
        y = word[i - 1]
        if x == y:
            return False
        counts[min(x, y), max(x, y)] += 1
    return sorted(counts.values()) in ([4], [1, 1, 3, 3], [1, 1, 1, 1, 2, 2])


def failures(d, where, k, a, b):
    """All failing orders of this test's exterior contacts, in forward C order."""
    prefix, outside, suffix = [], [], []
    n = len(d)
    for key, letter in marked_ends(d, where, a, b):
        if key <= a:
            prefix.append(letter)
        elif key <= a + n - k:
            outside.append(((a - key) % n, letter))
        else:
            suffix.append(letter)
    for order in permutations(outside):
        word = prefix + [m for _, m in reversed(order)] + suffix
        if not passes(word):
            yield frozenset((x, y) for (x, _), (y, _) in combinations(order, 2))


def survives(state):
    """Propagate only comparisons necessary in every common failing order."""
    k = len(state[0])
    d, where = representative(state)
    rules = []
    for step in (1, 3, 5, 7):
        for a in range(k - step):
            options = list(failures(d, where, k, a, a + step))
            if not options:
                return False
            rules.append(options)

    before = set()
    while True:
        size = len(before)
        opposite = {(y, x) for x, y in before}
        for options in rules:
            possible = [p for p in options if p.isdisjoint(opposite)]
            if not possible:
                return False
            before.update(frozenset.intersection(*possible))
        if len(before) == size:
            return True
        # Transitive closure by allowing successive labels as intermediates.
        for v in range(k, len(d)):
            lower = {x for x, y in before if y == v}
            upper = {y for x, y in before if x == v}
            if lower & upper:
                return False
            before.update(product(lower, upper))


def slide(states):
    """Build arrows with surviving prefix and suffix, then trim both ends."""
    arrows = {}
    tested = 0
    for left in states:
        for state in extensions(left):
            right = suffix(state)
            if right not in states:
                continue
            tested += 1
            if survives(state):
                arrows[state] = left, right
    local = len(arrows)
    while True:
        live = {u for u, _ in arrows.values()} & {v for _, v in arrows.values()}
        kept = {s: (u, v) for s, (u, v) in arrows.items() if u in live and v in live}
        if len(kept) == len(arrows):
            return set(kept), tested, local
        arrows = kept


def first_four(state):
    """Restrict to 0,1,2,3 by merging the intervening gaps."""
    order, gaps = state
    cuts = [i for i, x in enumerate(order) if x < 4]
    return (tuple(order[i] for i in cuts),
            tuple(gap(sum(gaps[i:j])) for i, j in zip(cuts, cuts[1:] + [len(order)])))


def check():
    states = {((0, 1), (3, 2))}
    total = 0
    print(' k   tested   local   sliding   min-length')
    for k in range(3, 12):
        states, tested, local = slide(states)
        total += tested
        minimum = min(sum(gaps) for _, gaps in states)
        print(f'{k:2} {tested:8} {local:7} {len(states):9} {minimum:12}')
        if minimum < k + 1:
            raise AssertionError(f'length bound lost at k={k}')
    for state in states:
        if first_four(state) != ((0, 1, 2, 3), (3, 3, 3, 2)):
            raise AssertionError(f'unexpected restriction of {state}')
    print(f'{total} candidates; all {len(states)} final states restrict to (0123;3332).')


if __name__ == '__main__':
    check()
