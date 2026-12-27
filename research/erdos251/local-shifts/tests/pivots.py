"""Reconstruct a missing integer label from a suffix and an allowed shift."""
from collections import Counter
from shifts import primes, word, counts, table


def scan(values, k, Y, b, translate):
    # h raw suffix letters, with k of them kept. Y is an integer terminal.
    # Test to within 2^(-k-5) at the reconstructed label.
    h = len(values)
    N = 1<<h
    P = word(values)
    C = counts(values,k)
    assert P == sum(p << (h-i-1) for i,p in enumerate(values))
    menu = (1,2,3,4,7,11,16)
    cap = Counter()
    labels = Counter()
    keys = set()
    for Z,mult in C.items():
        cap[(2*Z)%(1<<k)] += mult
        q = ((Z+Y)<<(1+h-k))-P-Y
        t = (q+N//2)//N
        if (abs(q-N*t)<<(k+5)) > N:
            continue
        keys.add(2*Z-(t<<k))
        for u in menu:
            x = t-(u<<(b+1))
            # Direct comparison using the normalized tails on the two sides.
            diff = ((Z+Y)<<(1+h-k))-(x*N+P+Y)-(u<<(b+1+h))
            assert (abs(diff)<<(k+5)) <= N
            labels[x-translate] += mult
    assert len(keys) <= 1
    mass = sum(labels.values())
    limit = max(cap.values())*len(menu)
    assert mass <= limit
    for threshold in (1,2,3,5,10,20):
        assert threshold*sum(v>=threshold for v in labels.values()) <= limit
    return labels,max(cap.values()),limit


def main():
    p = primes(2000000)
    rows = [['start','raw','kept','guard','terminal','cap','mass','cap_times_menu',
             'distinct_labels','peak','at_actual_label']]
    for start in [98,1024,8192,65536]:
        for h in [3,6,9,12]:
            a = p[start+1:start+1+h]
            for kind in ['last','grid']:
                y = p[start+1+h]
                if kind == 'grid':
                    y += (-y-word(a))%(1<<h)
                for k in range(h+1):
                    b = (k+h+start)%5
                    got = scan(a,k,y,b,0)
                    z = 3*start+29
                    checked = scan([x-z for x in a],k,y-z,b,-z)
                    assert got == checked
                    c,m,bound = got
                    rows.append([start,h,k,b,kind,m,sum(c.values()),bound,
                                 len(c),max(c.values(),default=0),c[p[start]]])
    assert any(row[-2]>1 for row in rows[1:]) and any(row[-1]>0 for row in rows[1:])
    table('pivots.csv',rows)


if __name__=='__main__':
    main()
