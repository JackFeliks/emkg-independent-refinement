"""Sharp per-slot Lipschitz bounds for the 22 component boxes."""
from spatial import I,pt,lo,hi,upper,S,Q,o,np

def bounds(x,y,old,new,k):
    L=len(x)
    h=I(pt(2*lo/L).l,pt(2*hi/L).u)
    sq=o.guard.maxima(*([tuple(map(o.guard.scaled,row)) for row in z.tolist()] for z in (x,y)))
    def delta(r):
        r=[pt(float(v)) for v in np.max(r,axis=0)]
        X=(sum(a**2 for a in r[:7])+r[3]**2).sqrt()
        P=(sum(a**2 for a in r[11:18])+r[14]**2).sqrt()
        return [X,P,X/h,2*X/h,I(0,max(z.u for z in r[7:11]+r[18:])),
                2*I(0,max(r[9].u,r[10].u))/h,2*r[8]/h]
    a,b=delta(old),delta(new)
    slots=[]
    for j,z in enumerate(sq):
        c=pt(z).sqrt()
        if j in (2,3,5,6):c=c/h
        slots.append((c+a[j]+b[j]).u)
    budget=(h.sqrt()+pt(k)).sqrt()
    return dict(pass_slots=max(slots)<=budget.l,
                jump_upper=upper(Q(max(slots),S)),budget_lower=-upper(Q(-budget.l,S)),
                slots_upper=[upper(Q(v,S)) for v in slots],
                max_observation_error=upper(Q(max(z.u for z in b),S)))
