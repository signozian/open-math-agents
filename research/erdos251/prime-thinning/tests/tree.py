"""A finite selector with exactly evaluated conditional means.

This illustration uses four-block windows, two options, and rounded
phases in the four Gaussian units. It is a finite prefix of an allowable
schedule. It does not implement the full growing family of tests.
"""
from collections import deque
from io import StringIO
import csv
from model import primes, fold, cover, verify

SIZE = 8
KEEP = SIZE-1
STEPS = 512
DEPTH = 4
DEN = 1 << DEPTH
BASES = (2, 3, 6, 10)
FREQ = (1, 3, 5)
TESTS = [(b, h) for b in BASES for h in FREQ]
UNITS = ((1, 0), (0, 1), (-1, 0), (0, -1))


def columns(p):
    for i in range(0, SIZE*STEPS, SIZE):
        row = p[i:i+SIZE]
        lower = fold(row[:-1])
        upper = fold(row[:-2]+row[-1:])
        assert upper-lower == row[-1]-row[-2]
        yield (lower, upper)


def arguments():
    by_step = [[] for _ in range(STEPS)]
    for idx, (b, h) in enumerate(TESTS):
        m = h
        while m.bit_length() <= STEPS*KEEP:
            by_step[(m.bit_length()-1)//KEEP].append((idx, m))
            m *= b
    return by_step


def extend(prev, z):
    return (prev << KEEP) + z


def observations(prefix, i, cols, active):
    # Sum the quantized characters assigned to the i-th output block,
    # sampling all DEN equally likely completions of this window.
    width = DEPTH*KEEP
    shift = width+i*KEEP
    mask = (1 << shift)-1
    values = []
    for path in range(DEN):
        u = 0
        for j in range(DEPTH):
            bit = (path >> (DEPTH-1-j)) & 1
            u = extend(u, cols[i+j][bit])
        values.append(u)
    result = [[0]*(2*len(TESTS)) for _ in values]
    for idx, m in active:
        a = ((prefix*m) << width) & mask
        for u, v in zip(values, result):
            phase = ((a + (m & mask)*u) & mask) >> (shift-2)
            r, t = UNITS[phase]
            v[2*idx] += r
            v[2*idx+1] += t
    # Entries are kept in units of 1/DEN. Every subsequent average
    # is exact since the number of completions divides DEN.
    return [[DEN*x-sum(col) for x, col in zip(row, zip(*result))] for row in result]


def mean(table):
    assert len(table) > 0
    out = []
    for col in zip(*table):
        assert sum(col) % len(table) == 0
        out.append(sum(col)//len(table))
    return out


def add(x, y):
    return [a+b for a, b in zip(x, y)]


def norm2(x):
    return sum(a*a for a in x)


def select(cols, active):
    current = deque()
    final = [0]*(2*len(TESTS))
    state = final.copy()
    history = []
    number = 0
    for i in range(STEPS):
        if i <= STEPS-DEPTH:
            obs = observations(number, i, cols, active[i])
            assert not any(mean(obs))
            current.append(obs)
        children = []
        for bit in (0, 1):
            v = final.copy()
            for row in current:
                mid = len(row)//2
                v = add(v, mean(row[bit*mid:(bit+1)*mid]))
            children.append(v)
        u, v = children
        assert add(u, v) == [2*x for x in state]
        assert 2*(norm2(u)+norm2(v)) == 4*norm2(state)+norm2(add(u, [-x for x in v]))
        bit = int(norm2(u) > norm2(v))
        history.append([i, SIZE*i+SIZE-1-bit, bit, norm2(state), norm2(u), norm2(v)])
        number = extend(number, cols[i][bit])
        state = children[bit]
        for j in range(len(current)):
            row = current[j]
            mid = len(row)//2
            current[j] = row[bit*mid:(bit+1)*mid]
        if len(current[0]) == 1:
            final = add(final, current.popleft()[0])
    assert not current and final == state
    return number, history


def phases(number, active):
    J = STEPS*KEEP
    counts = [[0]*5 for _ in TESTS]
    for row in active:
        for idx, m in row:
            if m.bit_length() > J-64:
                continue
            v = m*number % (1 << J)
            q = v >> (J-2)
            error = m*cover(J)
            if v+error >= (q+1) << (J-2):
                q = 4  # This sample cannot be certified from the chosen prefix.
            counts[idx][q] += 1
    return [[b, h]+c for (b, h), c in zip(TESTS, counts)]


def export(name, headings, rows):
    out = StringIO()
    w = csv.writer(out, lineterminator='\n')
    w.writerow(headings.split())
    w.writerows(rows)
    verify(name, out.getvalue())


def main():
    p = primes(50_000)
    cols = list(columns(p))
    active = arguments()
    value, choices = select(cols, active)
    deleted = {c[1] for c in choices}
    kept = [x for i, x in enumerate(p[:SIZE*STEPS]) if i not in deleted]
    assert value == fold(kept) and len(kept) == STEPS*KEEP
    assert all(x < y for x, y in zip(kept, kept[1:]))
    export('choices.csv', 'step omitted_rank choice parent option_zero option_one', choices)
    records = phases(value, active)
    export('orbit.csv', 'base multiplier first second third fourth uncertain', records)
    J = len(kept)
    digits = value*10**60 >> J
    assert digits == ((value+cover(J))*10**60) >> J
    print(f'Checked {STEPS} potential steps on {SIZE*STEPS} primes. '
          f'The retained prefix has {J} terms.')
    print(f'Certified prefix for all continuations with index(i) <= 2*i+2: '
          f'{digits//10**60}.{digits%10**60:060d}')
    print('Classified', sum(sum(x[2:6]) for x in records),
          'phases, unresolved', sum(x[-1] for x in records))


if __name__ == '__main__':
    main()
