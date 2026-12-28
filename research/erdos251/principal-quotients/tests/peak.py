"""A small exact enclosure at the largest partial quotient."""
from io import BytesIO
from pathlib import Path
from prefixprice import read
from fractions import Fraction
from mmap import mmap, ACCESS_READ
from csv import DictReader
import sys

if not __debug__:
    raise SystemExit('Keep assertions enabled')
root = Path(__file__).parent


def encoded(t):
    data = bytearray()
    while t >= 128:
        data.append(128 | (t % 128))
        t //= 128
    data.append(t)
    return bytes(data)


def excerpt(path, digit):
    with path.open('rb') as f, mmap(f.fileno(), 0, access=ACCESS_READ) as data:
        token = encoded(digit)
        offset = data.find(token)
        while offset > 0 and data[offset-1] >= 128:
            offset = data.find(token, offset+1)
        assert offset >= 4096 and offset+4096 < len(data)
        buf = data[offset-4096:offset+4096]
    start = 1
    while buf[start-1] >= 128:
        start += 1
    numbers = []
    a, step = 0, 1
    for b in buf[start:]:
        a += (b%128)*step
        step *= 128
        if b < 128:
            numbers.append(a)
            a, step = 0, 1
    idx = numbers.index(digit)
    assert 180 < idx < len(numbers)-180
    return numbers[idx-180:idx+181]


def interval(digits):
    lo, hi = Fraction(0), Fraction(1)
    for z in digits[::-1]:
        lo, hi = 1/(z+hi), 1/(z+lo)
    return lo, hi


def common_floor(lo, hi, k):
    low = int(lo*10**k)
    high = int(hi*10**k)
    assert low == high
    return low


def window(prefix, path, write):
    with (root/(prefix+'profile.csv')).open() as f:
        t = {k:int(v) for k,v in next(DictReader(f)).items()}
    file = root/(prefix+'peak.txt')
    digit = t['largest']
    assert digit > t['second']+4 and digit > 10
    assert t['count']-t['index'] > 1000 and t['index'] > 1000
    assert t['denominator_bits'] < 2**31
    if write:
        file.write_text(' '.join(map(str,excerpt(path,digit)))+'\n')
    v = list(map(int,file.read_text().split()))
    assert len(v)==361 and all(x>=1 for x in v) and v[180]==digit
    if path is not None:
        assert v == excerpt(path,digit)
    a,b = interval(v[:180][::-1])
    c,d = interval(v[181:])
    # All 361 digits are before the cut whose two endpoint errors
    # were checked on the entire tail interval.
    lo = 1/(digit+b+d)
    hi = 1/(digit+a+c)
    assert 0 < lo < hi < Fraction(1,t['second']+2)
    minimum = common_floor(lo,hi,48)
    assert t['peak_parity'] == int(bool(prefix))

    j = t['top_at']
    assert t['at'] == j and 182 <= j < 32768-180
    assert t['top_num'] == t['quotient']+2
    assert t['top_den'] == t['weight'] == 28306
    assert t['price_parity'] == 1
    with BytesIO(bytes.fromhex((root/(prefix+'first.hex')).read_text())) as f:
        initial = [read(f) for i in range(j+180)]
    a,b = interval(initial[j-181:j-1][::-1])
    c,d = interval(initial[j:j+180])
    assert initial[j-1] == t['quotient']
    # The optimal real constant is the reciprocal of the smallest
    # bit-weighted product, with the weight in the denominator.
    x = (t['quotient']+a+c)/t['weight']
    y = (t['quotient']+b+d)/t['weight']
    assert x > Fraction(t['runner_num'],t['runner_den'])
    assert t['cost']-1 < x < y < t['cost']
    best = common_floor(x,y,48)
    print('Checked minimum product times 10^48, rounded down:',minimum)
    print('Checked optimal coefficient times 10^48, rounded down:',best)
    return lo,hi,x,y


def main():
    args = sys.argv[1:]
    write = args[:1] == ['--write']
    args = args[int(write):]
    assert len(args) in (0,2) and (not write or args)
    files = list(map(Path,args)) if args else [None,None]
    u,v,x,y = window('',files[0],write)
    a,b,c,d = window('double-',files[1],write)
    assert max(u,2*a) < min(v,2*b)
    assert max(x,2*c) < min(y,2*d)


if __name__ == '__main__':
    main()
