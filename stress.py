"""Exact tests for the sharp correction and several invalid extensions."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit('Enable assertions')

def mean(vals, mass):
    return sum(v*p for v,p in zip(vals,mass,strict=True))

def huber(w,d):
    return (d*d-max(0,d-2*w)**2)/(4*w)

def rank(rows,mass,w,V):
    # The rank-one realisers attain the minimum product for these row means.
    H=mean([h for h,g in rows],mass)
    G=mean([g for h,g in rows],mass)
    M=mean([h*g for h,g in rows],mass)
    f=M*M/(H*G) if H*G else F(0)
    D=mean([V(abs(h-g)) for h,g in rows],mass)
    return f-w*(H+G)+w*w+2*w*D

def run():
    w=F(11,50)
    b=F(33,200)
    W=lambda d:max(d/4,d-b)
    V=lambda d:huber(w,d)
    grid=[F(x,100) for x in (0,1,11,21,22,23,33,43,44,45,66,160,500)]
    count=0
    for x,y,t in product(grid,grid,grid):
        for p in [F(0),F(1,10000),F(1,10),F(1,2),F(1)]:
            rows=[(t,t),(x,y),(y,x)]
            for mass in [(1-p,p/2,p/2),(1-p,p,0),(1-p,p/3,p/3)]:
                assert W(abs(x-y))>=V(abs(x-y))
                assert rank(rows,mass,w,V)>=0
                count+=1
    print('Rank-one profiles, including subprobabilities',count)

    p=F(1,100)
    mass=(1-p,p/2,p/2)
    weak=[
        ('offset 0.166',F(221,1000),lambda d:max(d/4,d-F('.166'))),
        ('drop the second line',2*w,lambda d:d/4),
        ('allow negative row means',3*w,V),
    ]
    for name,d,correction in weak:
        rows=[(w,w),(w+d/2,w-d/2),(w-d/2,w+d/2)]
        gap=rank(rows,mass,w,correction)
        assert gap<0
        print(name,'fails with d =',d,'and slack',gap)
    assert rank([(w/2,w/2)],[F(2)],w,V)<0
    print('Mass 2 fails even for constant kernels')
    print('Atom + auxiliaries + mass loss',F('0.00001')+3*F('0.000001')+F('0.0000000001'))
    assert F('0.000793')*F('0.9999999999')>F('0.000792')
    assert F('.000395')-F('.0072')*b==-F('.000793')
    assert F('0.0000130001')<F('.000015')
    assert F(9,550)*w==F('0.0036') and F(9,550)*w*w==F('.000792')
if __name__=='__main__':
    run()
