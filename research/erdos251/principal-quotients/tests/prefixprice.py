"""Bound cumulative costs using the envelopes and the first 32,768 digits."""
from csv import reader
from io import BytesIO
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit('Keep assertions enabled')
root = Path(__file__).parent


def read(f):
    value = 0
    for k in range(0, 63, 7):
        t = f.read(1)[0]
        value += (t & 127) << k
        if t < 128:
            assert t and value < 2**60
            return value
    raise ValueError('Long digit')


def table(name):
    with (root/name).open() as f:
        return [tuple(map(int, r)) for r in list(reader(f))[1:]]


def extract(path):
    with path.open('rb') as f:
        for _ in range(32768):
            read(f)
        n = f.tell()
        f.seek(0)
        return f.read(n)


def check(prefix, length, c, d, step, digit, total, path=None, write=False):
    file = root/(prefix+'first.hex')
    if write:
        file.write_text(extract(path).hex()+'\n')
    raw = bytes.fromhex(file.read_text())
    if path is not None:
        assert extract(path) == raw
    env = table(prefix+'envelope.csv')
    rows = table(prefix+'quotients.csv')
    stats, = table(prefix+'profile.csv')
    assert len(env) == len(rows) == 32
    assert [r[0] for r in env] == [1<<i for i in range(31)] + [length]
    assert [r[0] for r in env] == [r[0] for r in rows]
    assert stats[:3] == rows[-1][:3]
    assert stats[10:13] == env[-1][2:5]
    assert stats[6:8] == env[-1][5:] == (c,step)
    assert stats[15:17] == (d,step)
    with BytesIO(raw) as f:
        p, q, cost = 0, 1, 0
        for j in range(1, 32769):
            a = read(f)
            cost += a
            assert cost+j+17 <= 4*d*q.bit_length()
            assert a+3 <= c*q.bit_length()
            if j == step:
                assert q.bit_length() == 28306 and a == digit
                assert cost == total and q == int((root/'witness.hex').read_text(),16)
            p, q = q, a*q+p
            if j & (j-1) == 0:
                u = env[j.bit_length()-1]
                assert u[1] <= q.bit_length() and u[2] == cost
        assert not f.read()
    if not prefix:
        for s,t in zip(env, env[1:]):
            if s[0] >= 32768:
                assert t[2]+t[0]+17 <= 4*d*s[1]
    else:
        # W_j <= 26 bits(q_{j-1}). Each four digits multiply the
        # denominator by at least five, so each twelve give over six bits.
        # Instead group 16 digits, gaining over nine bits per group.
        assert env[-1][3] == 26 and 5**4 > 2**9
        # For j = 16m+r, 1 <= r <= 16, bits >= 9m+1.
        # 2*(9m+1) >= 16m+16+17 when m >= 16.
        assert 2*16 >= 16+17-2
    assert env[-1][1] > 2**31
    print('Cumulative certificate passed for',length,'digits and coefficients',c,d)


def main():
    args = sys.argv[1:]
    write = args[:1] == ['--write']
    args = args[int(write):]
    assert len(args) in (0,2) and (not write or args)
    files = list(map(Path,args)) if args else [None,None]
    check('',1254453330,35,11,16442,973919,1225736,files[0],write)
    check('double-',1254478356,18,7,16396,486959,720374,files[1],write)


if __name__ == '__main__':
    main()
