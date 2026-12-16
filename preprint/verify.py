"""Exact finite checks and a score-only reconstruction. Python >=3.10; no imports outside stdlib."""
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from functools import cache

M = (3,2,4,5,1,1,2,3,1,2,2,1,1,1,4,3)
N = (1,1,3,3,2,2,1,1,4,1,5,4,2,2,3,1)
H = (6,6,7,7,5,5,6,6,5,6,6,5,5,5,7,6)
WORDS = range(128)


def sign(x, u):
    """Bit 0 is lag 1; the character multiplies (2*bit - 1)."""
    return (-1)**((u & ~x).bit_count())


def target(x):
    return sign(x, 1 << (H[x % 16] - 1))


def machine(table):
    def state(x):
        w = x % 16
        return w, (x >> 4) & table[w]

    cells = defaultdict(list)
    for x in WORDS:
        cells[state(x)].append(x)
    assert Counter(map(len, cells.values())) == {4: 24, 2: 16}
    edges = {}
    for (w, s), xs in cells.items():
        for b in (0, 1):
            v = (2*w+b) % 16
            dest = v, (2*s + w//8) & table[v]
            assert {state((2*x+b) % 128) for x in xs} == {dest}
            edges[(w, s), b] = dest
    return cells, edges


def score_oracle(cells):
    # This is the entire interface used by recover. A lag beyond seven gives zero.
    @cache
    def post(u):
        if u >= 128:
            return (0,) * len(cells)
        return tuple(F(sum(sign(x, u) for x in xs), len(xs)) for xs in cells.values())

    def score(*masks):
        assert len(masks) in (1, 2)
        rows = [post(u) for u in masks]
        return sum(F(len(xs), 128)*sum(z)**2
                   for xs, z in zip(cells.values(), zip(*rows)))
    return score


def checks(cells, score):
    # Marginals and the diagonal predictor are computed by direct enumeration.
    def law(f):
        out = Counter()
        for xs in cells.values():
            out[F(sum(map(f, xs)), len(xs))] += F(len(xs), 128)
        return out

    laws = [law(lambda x: sign(x, u)) for u in WORDS]
    coeff = [F(sum(target(x)*sign(x, u) for x in WORDS), 128) for u in WORDS]
    assert coeff[0] == 0 and sum(c*c for c in coeff) == 1
    diag = sum(c*c*score(u) for u, c in enumerate(coeff))
    assert diag == F(59, 128)
    y = law(target)
    acc = sum(p*(1+abs(z))/2 for z, p in y.items())
    risk = 1 - sum(p*z*z for z, p in y.items())
    cross = (score(16, 17) - score(16) - score(17))/2
    return laws, (acc, risk, cross, 1-diag)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y) if a and b)


def apply(x, mat):
    return tuple(dot(x, col) for col in zip(*mat))


def recover(score):
    """No state count, window, transition table, or state names are supplied."""
    calls = 0
    lag = 0

    @cache
    def query(*masks):
        nonlocal calls, lag
        calls += 1
        lag = max(lag, *(u.bit_length() for u in masks))
        return F(score(*masks))

    def gram(u, v):
        if u == v:
            return query(u)
        if not u or not v:
            return F(0)
        return (query(*sorted((u, v))) - query(u) - query(v))/2

    basis, inverse = [0], [[F(1)]]
    coords = {0: (F(1),)}
    # A growing list is a FIFO queue here. Store coordinates when first tested.
    for u in basis:
        for v in (2*u, 2*u+1):
            if v in coords:
                continue
            h = [gram(v, w) for w in basis]
            c = apply(h, inverse)
            residual = query(v) - dot(c, h)
            assert residual >= 0
            if residual == 0:
                coords[v] = c
                continue
            # Inverse of the enlarged Gram matrix via its Schur complement.
            inverse = [[a + ci*cj/residual for a, cj in zip(row, c)] + [-ci/residual]
                       for row, ci in zip(inverse, c)]
            inverse.append([-ci/residual for ci in c] + [1/residual])
            coords[v] = (0,)*len(basis) + (1,)
            basis.append(v)
    r = len(basis)
    assert lag <= r and calls <= 2*r*r+2*r+1

    def padded(v):
        return coords[v] + (0,)*(r-len(coords[v]))

    # Rows act on the right. Undo the two Walsh combinations.
    trans = [tuple(tuple(a + s*b for a, b in zip(padded(2*u), padded(2*u+1)))
                   for u in basis) for s in (-1, 1)]

    # In the synchronization case, find one constant transformation.
    # The search is finite but is not part of the oracle-query bound.
    def reset():
        unit = tuple(tuple(int(i == j) for j in range(r)) for i in range(r))
        todo = deque([((), unit)])
        seen = {unit}
        while todo:
            w, rows = todo.popleft()
            # Only basis row zero has mass 1; the rest span the zero-mass subspace.
            if not any(any(row) for row in rows[1:]):
                return w, rows[0]
            for b in (0, 1):
                child = tuple(apply(row, trans[b]) for row in rows)
                if child not in seen:
                    seen.add(child)
                    todo.append((w+(b,), child))
        raise ValueError("No reset transformation")

    word, start = reset()
    states, edges = [start], {}
    ids = {start: 0}
    for i, x in enumerate(states):
        for b in (0, 1):
            y = apply(x, trans[b])
            if y not in ids:
                ids[y] = len(states)
                states.append(y)
                assert len(states) <= r
            edges[i, b] = ids[y]
    assert len(states) == r
    return edges, word, (r, lag, calls)


def compare(actual, learned, w):
    # Ground truth enters only after recovery. Match graphs by a shared reset.
    starts = {q for q, _ in actual}
    for b in w:
        starts = {actual[q, b] for q in starts}
    assert len(starts) == 1
    labels = {0: starts.pop()}
    todo = deque([0])
    while todo:
        i = todo.popleft()
        for b in (0, 1):
            j = learned[i, b]
            q = actual[labels[i], b]
            if j not in labels:
                labels[j] = q
                todo.append(j)
            assert labels[j] == q
    assert 2*len(set(labels.values())) == len(actual) == len(learned)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are enabled.")
    laws = []
    for name, table, expected in [('M', M, (1, 0, F(1,8))), ('N', N, (F(1,2), 1, 0))]:
        cells, edges = machine(table)
        oracle = score_oracle(cells)
        marginal, values = checks(cells, oracle)
        laws.append(marginal)
        assert values[:3] == expected
        print(name, 'accuracy, NMSE, cross, diagonal NMSE:', *values)
        learned, word, stats = recover(oracle)
        compare(edges, learned, word)
        print(name, 'isomorphic; rank, largest lag queried, calls:', *stats)
    assert laws[0] == laws[1]
    print('All 127 nonconstant posterior laws match.')


if __name__ == '__main__':
    main()
