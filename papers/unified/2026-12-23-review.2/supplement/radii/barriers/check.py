"""Exact infeasibility tests for frozen fieldwise radius systems."""
from fractions import Fraction as Q
import json
from pathlib import Path
src=Path(__file__).parent
for L,n,site in [(32768,3,24576),(65536,1,47808),(131072,1,97000)]:
    path=src/f'L{L}_d200_n{n}.sol'
    data=json.loads(path.read_text())
    m=json.loads(path.with_suffix('.json').read_text())
    if not (data['L']==m['L']==L and Q(data['k'])==Q(1,200) and data['step']==n and data['s']==24):
        raise ValueError('state metadata')
    rows=data['check']['rows']
    if not (len(rows)==22 and rows[0][0]==site and all(len(r)==25 and 0<=r[0]<L and r[1]==j and min(r[2:])>=0 for j,r in enumerate(rows))):
        raise ValueError('row shape, indices or sign')
    a=[[Q(x) for x in r[2:]] for r in rows]
    if n==1:
        target=Q(1102,1000) if L==65536 else Q(1487,1000)
        if not a[0][0]>target:raise ValueError('diagonal not large enough')
        print(L,site,'diagonal',a[0][0],'>',target)
    else:
        u=[Q(0)]*22
        for _ in range(5):
            u=[r[-1]+sum(aij*v for aij,v in zip(r[:22],u,strict=True)) for r in a]
        cap=Q(data['outer'])*Q(m['weights'][0])
        if not u[0]>Q('9.1227e-9')>Q('8.8734e-9')>cap:raise ValueError('cap test')
        print(L,site,'fifth iterate > 9.1227e-9 > 8.8734e-9 > cap')
