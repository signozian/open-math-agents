"""Rational bounds for the two-factor minorant and the distribution level."""
from fractions import Fraction as Q


def log_bracket(x):
    """Use 250 terms of twice atanh. The remainder is geometric."""
    y = (x - 1) / (x + 1)
    assert abs(y) < 1
    s = 2 * sum(y**j / j for j in range(1, 501, 2))
    err = 2 * abs(y)**501 / (501 * (1-y*y))
    return s-err, s+err


def log_lower(x):
    return log_bracket(x)[0]


def log_upper(x):
    return log_bracket(x)[1]


def up(a, b):
    return (a+b-1)//b


def remainder(n=128, scale=10**12, m=32):
    """Upper rectangles for the terms of even order four through m."""
    assert m >= 4 and m % 2 == 0
    h = [0]*(3*n+1)
    for j in range(3*n-1, 2*n-1, -1):
        h[j] = h[j+1] + up(scale, j-n)
    total = Q(0)
    for i in range(2, m+1):
        a = [0]*(len(h)+n)
        for j in range(len(h)-2, 2*n-1, -1):
            a[j+n] = a[j+n+1] + up(h[j], j)
        for j in range(2*n, 3*n):
            a[j] = a[3*n]
        h = a
        if i >= 4 and i % 2 == 0:
            total += Q(h[2*n], scale*(i+2)**2)
    total += Q(7, 10)*Q(9, 10)**(m+1)/((m+4)**2*(1-Q(9, 10)**2))
    return total


def run():
    U, V, tau = Q('.9615'), Q('.01925'), Q('.5149')
    C = 9*(U-Q(1,3))
    assert V == (1-U)/2 and Q(1,2) < U < 1
    assert tau*(2*U+V) > 1 and tau*V > Q('.009')
    a, b, c = Q('.022'), Q('.155'), Q('5.65')
    assert c < C
    assert all(c*t*t <= t-V for t in (a,b))
    assert C*b*b > b-V and 2*C*b > 1
    base = (c*(a-b+log_lower((1-a)/(1-b)))
            + V*log_lower(2*b) + (1-V)*log_lower(2*(1-b))
            - U*log_upper(2*U) - (1-U)*log_upper(2*(1-U)))
    assert base > Q('.0365')

    # Norm of the positive integral operator on the chosen envelope.
    assert log_upper(Q(2)) < Q('.7')
    assert log_upper(Q(3,2))+Q(1,3) < Q('.9')
    assert Q(4,3)**3/3 < Q('.9')
    s = Q('3.7')
    assert log_upper(3/(s-1)) < 1/(3*(s-1))
    assert s**4/(81*(s-1)) < Q('.9')
    second = C*log_upper(Q(3,2))*Q(9,7)*log_upper(Q(4,3))/32
    assert second < Q('.0265')
    tail = remainder()
    assert tail < Q('.00153')
    lower = base-second-C*tail
    assert lower > Q('.0013')
    print('Greaves base and two deductions (rounded for display)')
    print(f'{float(base):.10f} - {float(second):.10f} - {float(C*tail):.10f}')
    print(f'Certified positive margin greater than 0.0013 ({float(lower):.10f})')

    eta, nu, eps = Q(1,10**7), Q(1,10**5), Q(1,10**6)
    q = 3*eta
    A = q+2*tau-1+2*nu
    prefactor = 2*q+4*nu+Q(1,2)+nu
    first = prefactor+(Q(7,20)+eps)*(A+q+2*tau)+(tau+q)/4
    other = prefactor+(Q(3,8)+eps)*(A+q+2*tau)+(A+tau+q)/8
    slack = 8*nu+12*eta+2*eps
    assert first <= Q('.15')+Q('1.65')*tau+slack < 1-nu
    assert other <= Q('1.875')*tau+slack < 1-nu
    assert 3*eta < nu and 2*eta+Q('.42')+Q('.01') < Q('.48') < Q('.99')/2
    assert Q('.05')*eta*(4000/eta-6)*log_lower(Q(2))/11 > 10
    print('Two exponent bounds including smoothing (rounded for display)')
    print(f'{float(first):.12f} and {float(other):.12f}')
    for j in range(1,11):
        v = Q(11-j,11)
        b = v-Q('.06')
        assert b-Q('.01') > Q('.005')
        if j < 10:
            assert v-Q(1,11) < b-Q('.01')
        assert v < Q('.93') < Q('.94') < Q('.96') < Q('.99')
    print('All ten placement budgets and level inequalities passed.')


if __name__ == '__main__':
    run()
