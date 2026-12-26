"""Produce the rational witness intervals for the honeycomb price certificate."""
from functools import lru_cache

S = 10**8
Q = S**2
V = 100000 * S**3
H = 13 * S
LIMIT = S // 4

def first(lo, hi, test):
    while lo < hi:
        m = (lo + hi) // 2
        if test(m):
            hi = m
        else:
            lo = m + 1
    return lo

def radius(h):
    def spring(z):
        return 100*h*(S+z)+29*z*z <= 69*S*z
    def shell(z):
        return 100*h*S**3+73*z**4 <= 128*z*z*Q
    z = first(S//20000, S//2, shell)
    assert shell(z)
    if h <= 155*S//1000:
        r = first(S//20000, 2*S//5, spring)
        assert spring(r)
        z = min(z, r)
    return z

def lift(t, *ns):
    for n in ns:
        t = t**n*Q // Q**n
    return t

def weight(t):
    return (113*lift(t,10)+216*lift(t,5,25)+210*lift(t,16,32)+
            535*lift(t,15,9,10)+1160*lift(t,18,16,16)+17400*lift(t,18,32,32))

@lru_cache(None)
def checkvalue(h):
    z = radius(h)
    p = S-h
    x = 8155*S**3+53280*p*Q+107600*p*p*S+62000*p**3
    y = (16430*S+16370*p)*Q+1000*S*weight(Q-z*z)
    return 4*x*y+max(0,x-y)**2

def ok(l, h):
    v = checkvalue(h)
    w = H - 10*l
    c = 2600 if 100*l >= S else 3375
    return (889*V**2 <= v or
            1000000*V**2*w*w+c*w*H*v <= 169*S*l*1000000*v)

def table():
    l = 0
    while l < LIMIT:
        assert ok(l,l+1), l
        h = first(l+1, LIMIT+1, lambda h: not ok(l,h))-1
        assert ok(l,h)
        yield l, h, radius(h)
        l = h

def emit():
    rows = list(table())
    def lean_part(i, rs):
        l = rs[0][0]
        h = rs[-1][1]
        print('def strip' + str(i) + ' : List (ℕ × ℕ) := [')
        print(',\n'.join('  (%d,%d)' % (hi,z) for _,hi,z in rs) + ']\n')
        print('set_option maxRecDepth 4000 in')
        print('set_option maxHeartbeats 3000000 in')
        print(f'theorem strip{i}_ok : chart {h} strip{i} {l} := by decide +kernel\n')
    for i in range(3):
        lean_part(i+1,rows[59*i:59*i+59])

if __name__ == "__main__":
    emit()
