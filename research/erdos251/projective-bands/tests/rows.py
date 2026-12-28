"""Exact finite controls for the four-row and basis arguments."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from margins import primes
from subprocess import run
from tempfile import TemporaryDirectory
import sys

if not __debug__:
    raise SystemExit('Keep assertions enabled')


def geometry():
    p = primes()
    word = 0
    X = [Fraction(0)]
    for i in range(2*22):
        word = 2*word+p[i]
        if i&1:
            X.append(Fraction(word, 1 << (i+1)))
    assert all(x.denominator == 4**i for i, x in enumerate(X))
    count = 0
    for a, b, c, d in [(1,0,0,1), (3,5,2,7), (-3,-7,-1,-4), (4,-3,1,1)]:
        Y = [(a*x+b)/(c*x+d) for x in X]
        for i, j, k, l in combinations(range(1, len(X)), 4):
            def B(t, u):
                x = (X[u]-X[t])*4**u
                assert x.denominator == 1 and x.numerator%2
                return x.numerator

            def D(t, u):
                e = Y[t].denominator*Y[u].numerator-Y[u].denominator*Y[t].numerator
                assert e > 0
                return e

            x = 4**(k-j)*B(i,j)*B(k,l)*D(i,k)*D(j,l)
            y = B(i,k)*B(j,l)*D(i,j)*D(k,l)
            assert x == y
            assert D(i,j)*D(k,l) % 4**(k-j) == 0
            changed = Y[l]+Fraction(1, 4**(l+1))
            assert ((Y[j]-Y[i])*(changed-Y[k])*(X[k]-X[i])*(X[l]-X[j])
                    != (X[j]-X[i])*(X[l]-X[k])*(Y[k]-Y[i])*(changed-Y[j]))
            count += 1
    print(count, 'four-point identities and changed fourth-point controls passed.')


def bad_measurements():
    # Alter each type of integer bound at a single input and require rejection.
    base = Path(__file__).parent.resolve()
    with TemporaryDirectory() as d:
        folder = Path(d)
        (folder/'margins.py').write_bytes((base/'margins.py').read_bytes())
        for name in ('arcs.csv', 'bases.csv'):
            for f in ('arcs.csv','bases.csv'):
                (folder/f).write_bytes((base/f).read_bytes())
            data = (base/name).read_text().splitlines()
            k = 1 if name == 'arcs.csv' else data.index(next(x for x in data if x.startswith('32768,')))
            row = data[k].split(',')
            row[2 if name=='arcs.csv' else 3] = '1000000'
            data[k] = ','.join(row)
            (folder/name).write_text('\n'.join(data)+'\n')
            result = run([sys.executable, 'margins.py'], cwd=folder, capture_output=True, text=True)
            assert result.returncode and 'AssertionError' in result.stderr
    print('Both altered measurement tables were rejected.')


if __name__ == '__main__':
    geometry()
    bad_measurements()
