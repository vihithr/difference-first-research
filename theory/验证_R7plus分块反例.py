"""V6R20-R7+：用整数和分数复核静态码、分块机及小机转移。Python 3.10+。"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random


def words(n):
    return product((0, 1), repeat=n)


def hamming(word):
    """15 列原码或 12 列缩短码；列号从 16-n 到 15。"""
    first = 16 - len(word)
    a = 0
    for col, bit in enumerate(word, first):
        if bit:
            a ^= col
    if not a:
        return word
    flips = (a,) if a >= first else (8, 8 ^ a)
    return tuple(bit ^ (col in flips) for col, bit in enumerate(word, first))


DATA = tuple(col for col in range(1, 16) if col not in (1, 2, 4, 8))
MASK = (1 << 187) - 1


def pack(codeword):
    return sum(codeword[col-1] << i for i, col in enumerate(DATA))


def unpack(label):
    bits = [0] * 15
    syndrome = 0
    for i, col in enumerate(DATA):
        if label & (1 << i):
            bits[col-1] = 1
            syndrome ^= col
    for col in (1, 2, 4, 8):
        bits[col-1] = int(bool(syndrome & col))
    return tuple(bits)


def step202(state, bit):
    """固定块长版本：高 15 位是 1w，低 187 位是 17 个标签，最新在最低位。"""
    prefix = ((state >> 187) << 1) | bit
    if prefix < 1 << 15:
        return (prefix << 187) | (state & MASK)
    word = tuple((prefix >> i) & 1 for i in reversed(range(15)))
    return (1 << 187) | ((state << 11) & MASK) | pack(hamming(word))


def read202(state, m):
    """仅凭内部状态与要查的滞后 m >= 1，返回正负一符号的条件均值。"""
    prefix = state >> 187
    j = prefix.bit_length() - 1
    if m <= j:
        return 2 * ((prefix >> (m-1)) & 1) - 1
    slot, index = divmod(m-j-1, 15)
    if slot >= 17:
        return 0
    label = (state >> (11 * slot)) & 2047
    return F(7, 8) * (2 * unpack(label)[14-index] - 1)


def check_packed():
    """测试端保留输入作对照，机器的 step202 与 read202 均不能访问它。"""
    for x in words(15):
        y = hamming(x)
        assert unpack(pack(y)) == y
    rng = Random(202)
    stream = tuple(rng.randrange(2) for _ in range(15 * 40))
    state = 1 << 187
    for t, x in enumerate(stream, 1):
        state = step202(state, x)
        assert 0 < state < 1 << 202
        if t < 255:
            continue
        end = t - t % 15
        expected = [2*a-1 for a in reversed(stream[end:t])]
        for right in range(end, end-255, -15):
            y = hamming(stream[right-15:right])
            expected.extend(F(7, 8) * (2*a-1) for a in reversed(y))
        for m in range(1, 271):
            assert read202(state, m) == (expected[m-1] if m <= len(expected) else 0)
    print("packed: 202-bit transitions and lag readouts OK")


def fibers(n, encode):
    """枚举各标签的原像，返回标签概率与各坐标的条件均值（从老到新）。"""
    groups = defaultdict(list)
    for x in words(n):
        groups[encode(x)].append(x)
    law = {}
    means = {}
    for label, xs in groups.items():
        law[label] = F(len(xs), 2**n)
        means[label] = tuple(F(2 * sum(col), len(xs)) - 1 for col in zip(*xs))
    return law, means


def block_scores(law, means):
    n = len(next(iter(means.values())))
    return [sum(p * means[q][i]**2 for q, p in law.items()) for i in range(n)]


def lag_score(m, K, scores):
    """对一个确定的滞后，在每个相位先算平方投影，再平均。"""
    n = len(scores)
    total = F(0)
    for j in range(n):
        if m <= j:
            total += 1
        elif m <= j + K * n:
            total += scores[-1 - (m - j - 1) % n]
    return total / n


def check_small(K, wait):
    """3 位多数码，显式建立整张小机转移表。可选在标签 0 后跳过一个新输入。"""
    n = 3

    def majority(x):
        return int(sum(x) >= 2)

    law, means = fibers(n, majority)
    scores = block_scores(law, means)
    pi = {}
    for queue in product(law, repeat=K):
        for j in range(n):
            for w in words(j):
                pi[queue, w] = F(1, 2**(K + j))
        if wait and queue[0] == 0:
            pi[queue, None] = F(1, 2**K)
    norm = sum(pi.values())
    pi = {q: mass / norm for q, mass in pi.items()}

    def step(q, a):
        queue, w = q
        if w is None:
            return queue, ()
        w += (a,)
        if len(w) < n:
            return queue, w
        label = majority(w)
        return (label,) + queue[:-1], None if wait and label == 0 else ()

    edges = {q: (step(q, 0), step(q, 1)) for q in pi}

    def advance(row, sign0=1):
        # 分别以 (1,1) 或 (-1,1) 为系数实施右乘 P 或 D。
        result = {q: F(0) for q in pi}
        for q, mass in row.items():
            zero, one = edges[q]
            result[zero] += sign0 * mass / 2
            result[one] += mass / 2
        return result

    assert advance(pi) == pi
    row = advance(pi, -1)
    horizon = K * (n + int(wait)) + n - 1
    subtotal = F(0)
    for m in range(1, horizon + 2):
        actual = sum(row[q]**2 / pi[q] for q in pi)
        if not wait:
            assert actual == lag_score(m, K, scores)
        # 按实际状态解码：最新前缀、已跳过的空位、各个标签的条件均值。
        for (queue, w), mass in pi.items():
            expected = [2 * a - 1 for a in reversed(w or ())]
            for i, label in enumerate(queue):
                if wait and label == 0 and (i > 0 or w is not None):
                    expected.append(0)
                expected.extend(reversed(means[label]))
            if m <= len(expected):
                assert row[queue, w] == mass * expected[m - 1]
        if m <= horizon:
            subtotal += actual
        row = advance(row)
    bound = K * sum(scores) + F(n * (n-1), 2) / norm
    assert subtotal >= bound if wait else subtotal == bound
    print(f"small: wait={wait}, states={len(pi)}, prefix={subtotal}, bound={bound}")


def check_code(n, K):
    law, means = fibers(n, hamming)
    assert len(law) == 2**(n - 4) and set(law.values()) == {F(1, len(law))}
    assert all(hamming(q) == q for q in law)
    scores = block_scores(law, means)
    W = sum(scores)
    assert all(sum(t*t for t in row) == W for row in means.values())
    horizon = n * K + n - 1
    values = [lag_score(m, K, scores) for m in range(1, horizon + 1)]
    assert lag_score(horizon + 1, K, scores) == 0
    count = len(law)**K * (2**n - 1)
    b = count.bit_length() - 1
    target = b + F(count - 2**b, 2**b)
    M = sum(values)
    assert M == K * W + F(n-1, 2) and M > b + 1
    print(f"n={n}, K={K}, labels={len(law)}, W={W}, lags=1..{horizon}")
    print(f"  states={2**n-1}*2^{K*(n-4)}, F(states)={target}, M1={M}, M1-{b+1}={M-b-1}")
    if n == 15:
        assert scores == [F(49, 64)] * n
        assert M == F(12943, 64) and b + 1 == 202
        prob = sum(p for q, p in law.items() if q[0] == 0)
        assert prob == F(1, 2)
        wait_count = count + len(law)**K * prob
        lower = K * W + F(n * (n-1), 2) / (n + prob)
        assert wait_count < 2**202 and lower - 202 == F(17, 1984)
        print(f"  aperiodic: prefix 1..{K*(n+1)+n-1} >= {lower}, excess >= {lower-202}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("需要启用断言，请去掉 -O 选项。")
    check_packed()
    check_small(K=2, wait=False)
    check_small(K=2, wait=True)
    check_code(n=12, K=120)
    check_code(n=15, K=17)
