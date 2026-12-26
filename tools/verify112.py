"""Exact direct verification of the tabulated cyclic digraphs, Python 3.10+."""
import json
from pathlib import Path

def require(p):
    if not p:raise ValueError("certificate failure")

def profile(n,D):
    require(all(0<d<n for d in D) and len(set(D))==len(D))
    arcs=[{(x+d)%n for d in D} for x in range(n)]
    neigh=[set(row) for row in arcs]
    for x in range(n):
        for y in arcs[x]:
            require(x not in arcs[y])
            require(arcs[x].isdisjoint(arcs[y]))
            neigh[y].add(x)
    # Every singleton can be shifted to vertex 0. Branch on the smallest
    # available vertex, counting independent sets containing 0.
    adj=[sum(1<<v for v in row) for row in neigh]
    coeff=[0]*(n+1)
    def visit(mask,size):
        if not mask:
            coeff[size]+=1
            return
        bit=mask&-mask
        v=bit.bit_length()-1
        visit((mask^bit)&~adj[v],size+1)
        visit(mask^bit,size)
    visit(((1<<n)-2)&~adj[0],1)
    coeff[0]=1
    for i in range(1,n+1):
        require(coeff[i]*n%i==0)
        coeff[i]=coeff[i]*n//i
    require(coeff[1]==n and coeff[2]==n*(n-1)//2-n*len(D))
    require(max(i for i,c in enumerate(coeff) if c)==len(D))
    return coeff[:len(D)+1]

if __name__=='__main__':
    src=Path(__file__).resolve().parents[1]/'data'/'steps112.json'
    for n,D in json.loads(src.read_text(encoding='utf-8')):
        c=profile(n,D)
        print(f'k({len(D)+1},3) >= {n+1}   Independent polynomial coefficients {c}',flush=True)
