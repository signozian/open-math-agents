"""Finite checks for the omitted-square coding formula, using only integers."""
from fractions import Fraction


def check_cost(u, m):
    # At the last point 2*m*m the remaining gap cost in the infinite square list is 4*m+6.
    offsets = [2*i*i for i in range(m+1) if i != u]
    tail = Fraction(4*m+6)
    for left,right in reversed(list(zip(offsets,offsets[1:]))):
        tail = (right-left+tail)/2
    assert tail == 6+Fraction(2*u+3,1 << (u-1))
    return tail


def check_all(max_bits=16):
    total = 0
    for bits in range(1,max_bits+1):
        u = bits+2
        value = check_cost(u,2*u+3)
        check_cost(u,u+1)
        modulus = 1 << (bits+1)
        for code in range(1<<bits):
            scale = ((2*code+1)*pow(2*u+3,-1,modulus)) % modulus
            assert 0 < scale < modulus and scale % 2 == 1
            center = value*scale
            assert center % 1 == Fraction(2*code+1,modulus)
            for sign in (-1,1):
                inside = center+Fraction(sign,2*modulus)
                assert int((inside % 1)*(1<<bits)) == code
            total += 1
    print('all odd dilations and midpoint identities verified for',total,'binary words')


if __name__ == '__main__':
    check_all()
