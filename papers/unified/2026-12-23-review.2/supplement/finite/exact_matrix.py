"""Standalone exact check. Standard Python, no NumPy, no compiled extension.
Read interval J=(k/2)*integral f', point A and the comparison C as binary64,
recompute every entry of I-A+AJ by integer dyadics, then verify every row.
"""
from pathlib import Path
import math,struct,hashlib,json,sys
from fractions import Fraction
here=Path(__file__).parent
n,L,d=704,32,22
def require(b,msg):
    if not b:raise ValueError(msg)
def get(stem,sz,digest):
    buf=(here/'data'/(stem+'.bin')).read_bytes()
    require(len(buf)==8*sz and hashlib.sha256(buf).hexdigest()==digest,stem+' digest')
    a=struct.unpack('<'+str(sz)+'d',buf)
    require(all(map(math.isfinite,a)),stem+' nonfinite')
    bits=max(f.as_integer_ratio()[1].bit_length() for f in a)-1
    def toint(x):
        m,dd=x.as_integer_ratio()
        return m<<(bits+1-dd.bit_length())
    return list(map(toint,a)),bits
def rearrange(j):
    cols=[[] for _ in range(n)]
    # For a fixed output column j the input row sits at i=j-offset.
    for site in range(L):
        for field in range(d):
            out=cols[d*site+field]
            for offset in range(-2,3):
                origin=(site-offset)%L
                for a in range(d):
                    i=d*origin+a
                    index=2*((origin*5+(2+offset))*d*d+a*d+field)
                    left,right=j[index:index+2]
                    require(left<=right,'inverted interval')
                    if left or right:out.append((i,left,right))
    return cols
def entry(A,r,j,col,abits,jbits):
    lo=hi=(((1<<abits) if r==j else 0)-A[j])<<jbits
    for ix,left,right in col:
        t=A[ix]
        if t>=0:
            lo+=t*left
            hi+=t*right
        else:
            lo+=t*right
            hi+=t*left
    return max(-lo,hi)
def check_core(a,ab,j,jb,c,cb,w):
    cols=rearrange(j)
    expect=ab+jb
    require(len(w)==n and min(w)>0,'weights')
    m=Fraction(0)
    count=0
    equal=0
    for r in range(n):
        row=a[r*n:(r+1)*n]
        total=0
        for t,col in enumerate(cols):
            small=entry(row,r,t,col,ab,jb)
            large=c[r*n+t]
            require((small<<cb)<=(large<<expect),('miss',r,t))
            equal+=(small<<cb)==(large<<expect)
            total+=large*w[t]
            count+=1
        require(total<w[r]<<cb,('no contraction',r))
        m=max(m,Fraction(total,w[r]<<cb))
    print('covered',count,'tight',equal,'all row checks',n,'worst',m,float(m),flush=True)
    # Controls exercise math independently of digest validation.
    r=0
    t=next(i for i,col in enumerate(cols) if entry(a[:n],0,i,col,ab,jb)>0)
    require(entry(a[:n],0,t,cols[t],ab,jb)>0,'zero C failed to obstruct')
    bad=w.copy();bad[r]=0
    require(not sum(c[r*n+i]*bad[i] for i in range(n)) < (bad[r]<<cb),'zero weight failed')
    print('rejected zero cover and zero weight')
    return m
def check(label):
    l=json.loads((here/'logs'/(label+'.json')).read_text())
    idx=len(l['steps'])-1
    meta=l['steps'][idx]
    require(l['passed'] and meta['passed'] and l['mode']==0,'scope')
    a,ab=get(label+'-A',n*n,l['A'])
    j,jb=get(label+f'-{idx}-J',2*n*5*d,meta['J'])
    c,cb=get(label+f'-{idx}-C',n*n,meta['C'])
    w=meta['integers']
    require(hashlib.sha256(struct.pack('<704q',*w)).hexdigest()==meta['w'],'weights')
    print(label,'common scale exponents',ab,jb,cb,flush=True)
    v=check_core(a,ab,j,jb,c,cb,w)
    require(v<=Fraction(meta['q'])<1,'claimed q')
    print('PASS',label,'at round',idx)
if __name__=='__main__':
    require(sys.argv[1:]==['anchored'],'use exact_matrix.py anchored for the final round only')
    check('anchored')
