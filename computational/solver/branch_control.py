"""Finite parametric covering by uniform inclusions with unique common nodes."""
from homogeneous import check,start,solve,dec,Q,D,S,root,pt,localcontext,json
import math

def witness(t,r,width=0):
    y=solve.step(solve.initial(D(0)),dec(t),D('1e-62'))[0]
    return check(start,tuple(map(Q,y)),t,0,pt(r).u,L=8192,halfwidth=width)

def verify():
    dt=Q(1,200)
    nodes=[witness(i*dt,Q('1e-20')) for i in range(31)]
    pieces=[]
    if nodes[0]['out'] is None or any(abs(Q(y)-x)>Q(nodes[0]['r'],S)
                                    for x,y in zip(start,nodes[0]['center_y'])):
        raise ArithmeticError('zero')
    for j in range(30):
        c=witness(j*dt+dt/2,Q('0.015'),dt/2)
        if c['out'] is None: raise ArithmeticError(('tube',j,c['q']/S,c['d']/S))
        for z in nodes[j:j+2]:
            if z['out'] is None:raise ArithmeticError('node')
            dist=max(abs(Q(a)-Q(b)) for a,b in zip(z['center_y'],c['center_y']))
            if dist+Q(z['r'],S)>Q(c['r'],S):raise ArithmeticError('nesting')
        pieces.append(c)
    if nodes[20]['status']!='certified' or nodes[-1]['status']!='certified_root_outside_jump':
        raise ValueError('jump polarity')
    for z in (nodes[20],nodes[-1]):
        print(z['k'],z['status'],'jump',math.sqrt(z['jump2_lower']/S),math.sqrt(z['jump2_upper']/S),
              'budget',math.sqrt(z['budget2_lower']/S))
    print(len(pieces),'uniform contractions, max q',max(r['q']/S for r in pieces),
          'max fixed point distance',max(r['out']/S for r in pieces))
    (root/'results/continuation.json').write_text(json.dumps(dict(nodes=nodes,pieces=pieces),indent=2)+'\n')

if __name__=='__main__':
    with localcontext() as ctx:
        ctx.prec=85
        verify()
