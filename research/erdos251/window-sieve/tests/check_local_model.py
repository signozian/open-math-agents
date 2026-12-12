"""Finite algebra checks for the progression argument. Python standard library only."""
from decimal import Decimal as D, getcontext
from itertools import combinations, product
from fractions import Fraction
from math import prod
getcontext().prec = 70
TOL = D('1e-56')


def y(d, k, i, residue):
    if residue >= k:
        return 1 / D(d-k).sqrt()
    a = 1 / (D(d).sqrt() + D(d-k).sqrt())
    return a - (D(d).sqrt() if residue == i else 0)


def verify_gram():
    checks = 0
    for d, k in [(5, 2), (7, 3), (16, 5), (37, 6), (97, 8)]:
        rows = [[D(1)] + [y(d,k,i,s) for i in range(k)] for s in range(d)]
        for i,j in product(range(k+1), repeat=2):
            mean = sum(row[i]*row[j] for row in rows) / d
            assert abs(mean-int(i == j)) < TOL
            checks += 1
        a = 1 / (D(d).sqrt() + D(d-k).sqrt())
        for size in (1,2):
            for blocked in combinations(range(k), size):
                for label,row in enumerate(rows):
                    if label in blocked:
                        continue
                    rhs = (1+a*sum(row[i+1] for i in range(k) if i not in blocked)) / (D(d).sqrt()-size*a)
                    for i in blocked:
                        assert abs(row[i+1]-rhs) < TOL
                        checks += 1
    return checks


def verify_product():
    # A finite assignment with three primes and three candidate labels.
    # Enumerate all permitted states and all assignment pairs independently.
    primes = (7, 11, 13)
    core = 2
    k = 3
    dims = [p-core for p in primes]
    arrays = [[[y(d,k,i,s) for i in range(k)] for s in range(d)] for d in dims]
    coeff = {}
    for colors in product(range(-1,k),repeat=len(primes)):
        numbers = [prod(p for p, label in zip(primes, colors) if label == i) for i in range(k)]
        if prod(numbers) > 100:
            continue
        profiles = [1 / (1 + D(i+2)*D(r).ln()/100) for i,r in enumerate(numbers)]
        coeff[colors] = prod(profiles) / D(prod(numbers)).sqrt()
    def val(labels):
        return sum(c*prod(arrays[j][labels[j]][i] for j,i in enumerate(t) if i >= 0)
                   for t,c in coeff.items())
    plain = sum(val(v)**2 for v in product(*(range(d) for d in dims))) / prod(dims)
    assert abs(plain - sum(c*c for c in coeff.values())) < TOL
    # Remove one globally marked label plus one possible local collision.
    count = 0
    for banned in [({0},{0},{0}), ({1,2},{1,2},{1,2}), ({0,1},{0,4},{0,2}), ({1},{4},{7})]:
        reduced = {}
        for colors, c in coeff.items():
            terms = {(): c}
            for pos, role in enumerate(colors):
                blocked = {i for i in banned[pos] if i < k}
                if role in blocked:
                    d = dims[pos]
                    a = 1 / (D(d).sqrt()+D(d-k).sqrt())
                    scalar = 1 / (D(d).sqrt()-len(blocked)*a)
                    local = [(-1,scalar)] + [(i,scalar*a) for i in range(k) if i not in blocked]
                else:
                    local = [(role,D(1))]
                terms = {prefix+(i,):value*weight for prefix,value in terms.items() for i,weight in local}
            for labels, value in terms.items():
                reduced[labels] = reduced.get(labels,D(0)) + value
        for labels in product(*[sorted(set(range(d))-b) for d,b in zip(dims,banned)]):
            test = sum(c*prod(arrays[j][labels[j]][i] for j,i in enumerate(t) if i>=0)
                       for t,c in reduced.items())
            assert abs(test-val(labels)) < TOL
            count += 1
    return count


def verify_dilation():
    def site(i):
        if i < 3: return 2*i*i
        if i == 3: return 14
        return 2*(i-1)**2
    n = 0
    for m in range(3,110):
        for dilation in (1, 3, 5, 21, 107, 10001):
            prefix = sum(Fraction(dilation*(site(i+1)-site(i)), 2**(i+1)) for i in range(m+1))
            end = Fraction(dilation*(4*m+6),2**(m+1))
            assert prefix+end == Fraction(37*dilation,8)
            n += 1
    return n


def verify_schedule():
    value=D('.85')
    total=D(0)
    for alpha in [D('.84'), D('.91')]:
        assert alpha < value
        total += D('.1245')
        value += D(2).ln()*D('.1245')*alpha/D('1.002')
        print('discount exponent after group',str(value)[:19])
    assert 2*total < D('.5') and value>D('1.0007')
    assert D('.85')>D(2)**(-D('.25'))


if __name__ == '__main__':
    print('one-prime identities checked:', verify_gram())
    print('conditioned product evaluations checked:', verify_product())
    print('exact dilation identities checked:', verify_dilation())
    verify_schedule()
