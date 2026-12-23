"""Exact witnesses for I and J. These calculations do not test infinite claims."""
from math import gcd

def step(x,d=1):
    return (3*x+d)//2 if x%2 else x//2

def cycle(states,d=1,change=None):
    for a,b in zip(states,states[1:]+states[:1]):
        assert (change or {}).get(a,step(a,d))==b

cycle([9,14,7,11,17,26,13,20],change={20:9})
cycle([19,31,49,76,38],5)
assert step(40)==20
for x in [10,32]:
    while x!=1:
        assert x!=20 and x>0
        x=step(x)
for x in range(1,11):
    assert (x%5==0)==(step(x,5)%5==0)
w=[1,1,1,0,0]
def num(word):
    p=0
    for i,e in enumerate(word):
        p=3**e*p+e*2**i
    return p
D=2**len(w)-3**sum(w)
assert D==5 and D//gcd(D,num(w))==5
assert [num(w[i:]+w[:i]) for i in range(len(w))]==[19,31,49,76,38]
print('I and J: one altered edge, the increment-five cycle and the five rotations passed.')
