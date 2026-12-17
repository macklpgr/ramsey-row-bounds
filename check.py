"""Independent rational check of the last extension. Python 3.10+, no packages."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import json
import re

if not __debug__:
    raise SystemExit("Run without -O so that every assertion is active.")

ROOT = Path(__file__).resolve().parent / 'lean'
S = 10**11
TOTAL = S - 10000
EPS = 10**5


def source(name):
    return (ROOT / (name + '.lean')).read_text()


def parse(value):
    return json.loads(value.replace('⟨', '[').replace('⟩', ']'))


def lines(module, group):
    pattern = r'def (?:' + group + r') : List Line :=\s*(\[[^\]]+\])'
    return [pair for block in re.findall(pattern, source(module)) for pair in parse(block)]


@lru_cache(None)
def exp_below(x):
    # (1 + x/2^60)^(2^60) with every multiplication rounded down.
    unit = 10**65
    y = unit + (x * unit // 2**60)
    assert y >= 0
    for _ in range(60):
        y = y * y // unit
    return Q(y, unit)


@lru_cache(None)
def log_above(x):
    # log x = 2 atanh z. Bound the tail in absolute value by a geometric series.
    assert x > 0
    z = (x - 1) / (x + 1)
    assert abs(z) < Q(3, 5)
    partial = sum(z**k / k for k in range(1, 81, 2))
    return 2 * (partial + abs(z)**81 / (81 * (1-z*z)))


def grid(cells, z, C, A, B, v, D, r, T):
    def factor(s):
        return B * (1+v*s)**16 + D
    a = Q(-2048)
    rho = Q('0.99999')
    for end, tangent in cells:
        b, t = Q(end, 10**5), Q(tangent, 10**5)
        assert a < b <= 2048
        c = 0 if a+b < -10 else rho*r*exp_below(t)
        y = rho*exp_below(-Q('0.19')*b)/S
        for k in (factor(a) if 1+v*a >= 0 else D, max(factor(a), factor(b))):
            for s in (a, b):
                e = c*(1-t+(1+z)*s/2)+y-C-A*s-k*s*s/4
                assert k >= 0 and e >= 0
                assert (c*(1-z)-2*T*s)**2 <= 4*(k+Q('0.0144'))*e
        a = b
    assert a == 2048


def profile(name, plan, slope, offset):
    text = source(name)
    phi, theta, weight, limit, _, _ = plan
    vals = re.search(r'Profile : Profile := ⟨([^⟩]+)⟩', text).group(1)
    z, C, A, B, v, A2, D, r, T = map(Q, vals.split(','))
    assert A == A2 and z*S == theta and r == 1 and T == -slope
    assert Q(limit, S)+offset <= C and 0 < limit <= S
    assert all(0 <= u <= 1 for u in (C, A, B, D)) and 0 <= v <= Q(1, 4)
    assert min(phi, theta) >= 13*S//100 and max(phi, theta) < S and weight >= S
    assert 240*B*v*v >= Q(9, 550)
    cells = [tuple(map(int, m)) for m in re.findall(r'\((-?\d+), (-?\d+)\)', text)]
    split = next(i+1 for i, (end, _) in enumerate(cells) if end == 2048*10**5)
    grid(cells[:split], z, C, A, B, v, D, r, T)
    grid(cells[split:], Q(phi, S), C, A, B, v, D, Q(weight, S), -T)
    print(name, 'cells by orientation:', split, len(cells)-split)
    return (A, B, v, D), len(cells)


def price(p, j, k, a, b, plan, witness):
    # Bound the logs directly. Ignore the stored logarithm approximations.
    phi, theta, weight, limit, _, _ = plan
    q = TOTAL-p
    assert min(p, q) >= 16*S//100
    def term(p, q, j, k, a, z, r):
        boost = 1 + Q((S-q)*z, q*S)
        entropy = (Q(q, S)*boost*log_above(boost)
                   + Q((S-q)*(S-z), S*S)*log_above(Q(S-z, S)))
        exponent = (-Q(j*a, S*S) + Q(j+EPS, S)*log_above(Q(S, p))
                    + Q(k+EPS, S)*entropy + Q(3, 10**6))
        assert exponent + log_above(Q(S, r)) < 0
    red, blue = witness[2][0], witness[3][0]
    term(p, q, j, k, a, theta, red)
    term(q, p, k, j, b, phi, blue)
    slack = Q(limit-red, S) - Q(weight*blue, S*S)
    assert slack >= 0
    return slack


def main():
    text = source('PushResult')
    pair = parse(re.search(r'def Token : PairOffer := (⟨[^\n]+⟩)', text).group(1))
    first, m = profile('Cloud', pair[0], Q('.0018'), Q('.000808'))
    second, n = profile('Rain', pair[1], Q('.0072'), Q('-.00038'))
    assert first == second and m+n == 9316
    table = []
    for name, key, length in [
            ('PushResult','additions',1), ('Connect','additions',14),
            ('Broad','additions',38), ('LateInputs',r'mono\d+',40),
            ('LateInputs','dual',38), ('DiagonalRamseyImpl/Witnesses',r'lines\d+',66)]:
        data = lines(name, key)
        assert len(data) == length, name
        table.extend(data)
    U, V = table[0]
    assert U == V == 56650500947
    assert log_above(Q(S,310498852260)) + Q(2*U, S) < 0
    def ref(index):
        x, y = table[index//2]
        return (y, x) if index%2 else (x, y)
    def mix(x, y, f, target):
        assert 0 <= f <= S
        for a, b, c in zip(x, y, target, strict=True):
            assert f*a + (S-f)*b <= c*S
    def anchor(row, a):
        i, j, f, c = row
        mix(ref(i), ref(j), f, (a, c))
        return c
    sweep = re.search(r'def sweep0 : SweepProof :=(.*?)\n\ntheorem', text, re.S)
    left, right, bands = parse(sweep.group(1).replace('Token','0'))
    assert len(bands) == 18
    for end in (left, TOTAL-right):
        assert log_above(Q(S,S-end-1000)) < Q(U,S)
    slacks = []
    for right_edge, index, j, k, a, b, x, y, u, v, i, f, lo, hi in bands:
        assert 0 < left < right_edge <= TOTAL and index == 0 and f == S
        assert min(j, k) > 0 and max(j, k)+EPS <= 563*S//100
        c, d = anchor(x, a), anchor(y, b)
        assert j*a+k*d <= (S+j+k)*u and k*b+j*c <= (S+j+k)*v
        mix((u, v), ref(i), f, (U, V))
        for p, values in ((left,lo),(right_edge,hi)):
            for (direct, reflected), plan in zip(values, pair, strict=True):
                slacks.append(price(p, j, k, a, b, plan, direct))
                slacks.append(price(TOTAL-p, k, j, b, a, plan, reflected))
        left = right_edge
    assert left == right and len(slacks) == 144
    print('Final sweep:', len(bands), 'bands,', len(slacks), 'endpoint prices')
    print('Smallest slack after rounding up both terms:', min(slacks))
    print('Verified log rate', Q(2*U, S), 'is below log(3.1049885226).')


if __name__ == '__main__':
    main()
