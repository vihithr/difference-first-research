"""V6R23: exact finite diagnostics, not proofs of the general statements.
Run with Python 3.10+ (standard library only). No files are read or written.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def packing():
    triples = [set(t) for t in combinations(range(1, 16), 3) if t[0] ^ t[1] ^ t[2] == 0]
    assert len(triples) == 35
    for j in range(1, 16):
        pairs = [t - {j} for t in triples if j in t]
        assert len(pairs) == 7 and len(set.union(*pairs)) == 14
    h = F(5, 16)
    excess = 510 + 185 * h - 561
    bound = h * (2703 + 751 * excess)
    score = 7 + F(49, 64) * (255 - h)
    assert bound == F(625535, 256) < 51**2
    assert score == 202 - F(5, 1024)
    print(f"A: 35 triples, 7 per point; arithmetic bound {bound} < 2601; J2({h})={score}")


# R22 Spec40: w stores the newest four bits, low bit newest.
MA = (3, 2, 4, 5, 1, 1, 2, 3, 1, 2, 2, 1, 1, 1, 4, 3)
MB = (1, 1, 3, 3, 2, 2, 1, 1, 4, 1, 5, 4, 2, 2, 3, 1)
HT = (6, 6, 7, 7, 5, 5, 6, 6, 5, 6, 6, 5, 5, 5, 7, 6)


def obs(mask, x):
    w = x & 15
    return w, (x >> 4) & mask[w]


def rotate(mask, q, bit):
    w, s = q[-1]
    new = (2 * w + bit) & 15
    return ((new, (2 * s + (w >> 3)) & mask[new]),) + q[:-1]


def parity(x, u):
    zeros = ((~x) & u).bit_count()
    return 1 if zeros % 2 == 0 else -1


def scorecard(mask, k):
    for x, bit in product(range(128), range(2)):
        assert rotate(mask, (obs(mask, x),), bit) == (obs(mask, 2*x + bit),)
    # One more bit per residue than the machine can see.
    n = 8 * k
    fibers = defaultdict(list)
    outcomes = defaultdict(Counter)
    for x in range(1 << n):
        q = (obs(mask, 0),) * k
        for i in reversed(range(n)):
            q = rotate(mask, q, (x >> i) & 1)
        streams = [sum(((x >> (j+k*i)) & 1) << i for i in range(8)) for j in range(k)]
        assert q == tuple(obs(mask, word) for word in streams)
        y = tuple((word >> (HT[word & 15] - 1)) & 1 for word in streams)
        fibers[q].append(x)
        outcomes[q][y] += 1
    assert len(fibers) == 40**k
    assert set(sum(outcomes.values(), Counter()).values()) == {1 << (n-k)}
    acc = F(sum(max(c.values()) for c in outcomes.values()), 1 << n)
    if mask == MB:
        assert all(len(c) == 2**k and len(set(c.values())) == 1 for c in outcomes.values())
    # k=1: every mask. k=2: selected mixed masks, including unseen old positions.
    tests = range(1 << n) if k == 1 else [0, 1, 2, 3, 1 << 8, 257, 0x333, 0x2AA, 0x1BFF, 0x4001, 0xFFFF]
    laws = {}
    for u in tests:
        law = Counter()
        for xs in fibers.values():
            z = F(sum(parity(x, u) for x in xs), len(xs))
            law[z] += len(xs)
        if u >> (7*k):
            assert law == Counter({0: 1 << n})
        laws[u] = law
    gram = F(0)
    for xs in fibers.values():
        sums = [sum(parity(x, u) for x in xs) for u in (1 << (4*k), 1 + (1 << (4*k)))]
        gram += F(prod(sums), len(xs) * (1 << n))
    return laws, acc, gram


def check_pair():
    for k in (1, 2):
        a, acc_a, ga = scorecard(MA, k)
        b, acc_b, gb = scorecard(MB, k)
        assert a == b and (acc_a, acc_b) == (1, F(1, 2**k))
        assert (ga, gb) == (F(1, 8), 0)
        print(f"B: k={k}, {40**k} states, {len(a)} masks incl. empty; accuracy=({acc_a},{acc_b}), Gram=({ga},{gb})")


def block_score(n, labels):
    counts = Counter(labels)
    assert len(labels) == 1 << n and set(counts) == set(range(len(counts)))
    total = F(0)
    for a, size in counts.items():
        for i in range(n):
            s = sum(parity(x, 1 << i) for x, y in enumerate(labels) if y == a)
            total += F(s*s, size)
    return total / (1 << n)


def small_cover():
    for n in range(1, 8):
        for d in range((n+1)//2):
            size = 1 << n
            vol = sum(comb(n, i) for i in range(d+1))
            balls = [{x for x in range(size) if (x ^ c).bit_count() <= d} for c in range(size)]
            remain, labels, k = set(range(size)), [-1]*size, 0
            while remain:
                hit = max((ball & remain for ball in balls), key=len)
                assert len(hit)*size >= len(remain)*vol
                for x in hit:
                    labels[x] = k
                remain -= hit
                k += 1
            assert 2 <= k <= (n+1)*((size+vol-1)//vol)
            assert block_score(n, labels) >= F((n-2*d)**2, n)
            weights = [comb(n, i)*d**i*(n-d)**(n-i) for i in range(n+1)]
            assert weights[d] == max(weights) and sum(weights) == n**n
    print("C: greedy covers, weighted block scores, binomial modes for 1 <= n <= 7")


def renewal():
    # Use a dictionary so negative indices mean zero, not list wraparound.
    b = defaultdict(F, {0: F(1)})
    w = defaultdict(F, {15: F(1, 2), 16: F(-1, 2)})
    spent = F(0)
    for k in range(1, 513):
        window = [b[k-i] for i in range(1, 16)]
        assert sum(window) + b[k-16]/2 == 1
        assert sum(x*x for x in window) + b[k-16]**2/2 + spent == 1
        b[k] = (b[k-15]+b[k-16])/2
        if k >= 17:
            w[k] = (w[k-15]+w[k-16])/2
        assert w[k] == (b[k-15]-b[k-16])/2
        spent += w[k]**2
    assert w[240] == F(-1, 65536)
    mass = {255+i: F(sum(comb(17, i-j) for j in range(min(14, i)+1)) + comb(16, i), 31*2**16)
            for i in range(32)}
    assert sum(mass.values()) == 1 and min(mass.values()) > 0
    extra = {m: F(49, 64)*sum(p*w[m-r]**2 for r, p in mass.items()) for m in range(269, 303)}
    assert extra[269] == 0 and extra[270] == F(49, 260046848)
    assert extra[287] == F(12840009, 520093696) and extra[301] == F(12846673, 2080374784)
    total = 202 + F(17, 1984) + F(49, 64)*(1-F(2, 31))
    assert total == F(201103, 992)
    print(f"D: 512 finite energy identities; w[240]={w[240]}; inferred total IF bridge and limit hold: {total}")


def sync_block(n, labels, depth):
    # Actual transition matrix via sparse edges. Prefix=() is fresh; None is waiting.
    L = n+1
    freq = Counter(labels)
    pairs = list(product(range(2), freq))
    pi = {}
    for queue in product(pairs, repeat=depth):
        p = prod(F(freq[a], 2**L) for _, a in queue) / (n+F(3, 2))
        for j in range(L):
            for prefix in product(range(2), repeat=j):
                pi[queue, prefix] = p / 2**j
        if queue[0][0] == 0:
            pi[queue, None] = p
    assert sum(pi.values()) == 1
    assert len(pi) <= (2*len(freq))**depth * 2**L

    def step(q, x):
        queue, prefix = q
        if prefix is None:
            return queue, ()
        bits = prefix + (x,)
        if len(bits) < L:
            return queue, bits
        word = sum(b << i for i, b in enumerate(bits[1:]))
        return ((bits[0], labels[word]),) + queue[:-1], (() if bits[0] else None)

    edges = {q: (step(q, 0), step(q, 1)) for q in pi}
    image = set(pi)
    for bit in "1"*(L+1) + ("0"+"1"*L)*(L-1) + "1"*(depth*L):
        image = {edges[q][int(bit)] for q in image}
    assert len(image) == 1

    def push(v, signed=False):
        out = dict.fromkeys(pi, F(0))
        for q, (a, b) in edges.items():
            out[a] += (-v[q] if signed else v[q])/2
            out[b] += v[q]/2
        return out

    assert push(pi) == pi
    W = block_score(n, labels)
    period = n+F(3, 2)
    lower = W/period
    exception_mass = F(2, 2**depth)/period
    uncovered = F(0)
    for (queue, prefix), mass in pi.items():
        waits = sum(flag == 0 for flag, _ in queue) - int(prefix is None)
        stored = depth*L + waits + len(prefix or ())
        if stored < depth*L+1:
            uncovered += mass
    assert uncovered == exception_mass
    v = push(pi, signed=True)
    scores = []
    for _ in range(depth*L+2):
        scores.append(sum(v[q]**2 / pi[q] for q in pi))
        v = push(v)
    assert min(scores[:-2]) >= (1+W)/period
    assert scores[-2] >= (1+W)/period - exception_mass >= lower
    if (n, labels, depth) == (1, (0, 1), 1):
        assert scores == [F(4, 5), F(4, 5), F(3, 5), F(3, 10)]
        assert scores[-1] < lower
    print(f"E: n={n}, k={len(freq)}, K={depth}, {len(pi)} states; min={min(scores[:-2])}; "
          f"weak bound={lower}; at KL+1: {scores[-2]}, KL+2: {scores[-1]}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required. Run without -O.")
    packing()
    check_pair()
    small_cover()
    renewal()
    for cfg in [(1, (0, 1), 1), (2, (0, 1, 0, 0), 2), (2, (0, 1, 2, 2), 2), (3, tuple(range(8)), 1)]:
        sync_block(*cfg)
