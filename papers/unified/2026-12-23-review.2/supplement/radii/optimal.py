"""Exact solution of the four compressed systems. Python 3.10+, standard library.
The lists below are candidate active sites. The verifier checks each one
against every site, so the discovery method need not be trusted.
"""
from fractions import Fraction as F
import sys, math
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'verified'))
from dataset import compact,read_json,D,L,ROW,check,SCALE as W

SITE=[
[4093,4101,4687,4093,4090,3112,2589,4094,4084,4164,5079,4076,4087,4081,4092,4128,3298,4037,4086,5583,12288,3000],
[4088,4093,4005,4095,4090,3280,3686,4088,4069,4128,5168,4070,4063,4064,4072,4075,3824,4070,4078,106,12391,3247],
[12171,11963,11866,4074,12144,3792,3991,4087,857,4122,2038,4079,4056,4055,4078,4089,11755,4075,4115,72,12352,2827],
[12200,12005,12031,4070,12156,4042,4084,4075,667,12175,6906,4077,4069,4058,4076,4074,12036,4080,5992,217,12184,2835]]
def solve(policy):
    mat=[[F(W*(i==j)-x) for j,x in enumerate(r[:-1])]+[F(r[-1])] for i,r in enumerate(policy)]
    for j in range(D):
        p=mat[j][j]
        check(p!=0,'zero pivot')
        mat[j]=[x/p for x in mat[j]]
        for k in range(D):
            if k!=j:
                mat[k]=[x-mat[k][j]*y for x,y in zip(mat[k],mat[j])]
    u=[r[-1] for r in mat]
    check(min(u)>0 and all(sum(a*x for a,x in zip(row,u))+row[-1]==W*z for row,z in zip(policy,u)), 'linear solve')
    return u

def floor9(x):
    k=(x*10**9).__floor__()
    return f'{k//10**9}.{k%10**9:09}'
def verify(n):
    rows=compact(n,read_json(f'exact{n}')['raw_sha256'])
    policy=[ROW.unpack_from(rows,(site*D+j)*ROW.size) for j,site in enumerate(SITE[n-1])]
    u=solve(policy)
    den=math.lcm(*(x.denominator for x in u))
    v=[int(x*den) for x in u]+[den]
    pool=[[0]*(D+1) for _ in range(D)]
    q=m=0
    for i,r in enumerate(ROW.iter_unpack(rows)):
        j=i%D
        check(r[-1]>0 and sum(x*y for x,y in zip(v,r))<=W*v[j], 'nonmaximizing policy')
        q=max(q,sum(r[:-1]))
        m=max(m,sum(r))
        pool[j]=list(map(max,pool[j],r))
    check(m<W and q<W and max(sum(r[:-1]) for r in pool)<W,'row test')
    p=solve(pool)
    check(max(p)>1>max(u),'comparison')
    print(n, q, m, 'max u, j, reciprocal, pooled max, j (floors to 9 places)')
    print(floor9(max(u)),u.index(max(u)),floor9(1/max(u)),floor9(max(p)),p.index(max(p)))
    print('exact max',max(u),'pooled',max(p))
if __name__=='__main__':
    for n in range(1,5): verify(n)
