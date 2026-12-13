"""Dense global indexing, integer arithmetic and a check for a nonzero fringe."""
from field_boxes import check,approximate,ct,o,np,Q,weights,seed_bound,start,upper
from rigorous import I,pt,S
import unittest
import certify
probe=ct.CDLL(str(o.BASE/'probe.so')).probe
probe.argtypes=[ct.c_int,o.arr,o.arr,o.arr,o.arr,ct.c_double,ct.c_double,ct.c_double,o.arr,o.arr]

class Inverse(unittest.TestCase):
    def test_dense(self):
        L,s,k=12,3,Q(1,200)
        n=L*22
        x=start(L)
        y,_=o.propose(x,float(k))
        w=weights(L)
        old=np.nextafter(np.broadcast_to(w*seed_bound(x,w),x.shape),np.inf)
        outer=1e-8
        u,res=check(x,y,k,s,old,outer)
        self.assertEqual(res['status'],'certified')
        A=approximate(x,y,k,s)
        self.assertEqual(o.digest(A),res['A_hash'])
        R=np.empty((n,2))
        G=np.empty((L,5,22,22,2))
        self.assertEqual(probe(L,x,y,old,w,outer,-upper(-k),upper(k),R,G),0)
        def interval(v):return I(pt(float(v[0])).l,pt(float(v[1])).u)
        g=[{} for _ in range(n)]
        for site,b,a,c in zip(*np.where(np.any(G!=0,axis=-1))):
            g[site*22+a][((site+b-2)%L)*22+c]=interval(G[site,b,a,c])
        observed_fringe=False
        for site,comp in [(0,0),(0,14),(1,11),(L-1,4),(L-1,17),(5,19),(10,21)]:
            row=22*site+comp
            a=[pt(0)]*n
            for offset,block in enumerate(A[site,comp].reshape(-1,22)):
                j=((site+offset-s)%L)*22
                a[j:j+22]=[pt(float(z)) for z in block]
            h=a.copy()
            c=[pt(int(j==row))-v for j,v in enumerate(a)]
            delta=pt(0)
            for i,z in enumerate(a):
                if z.mag()==0:continue
                delta+=z*interval(R[i])
                for j,v in g[i].items():
                    c[j]+=z*v
                    h[j]+=z*v
            force=pt(delta.mag())/S
            contracted=pt(0)
            for j in range(n):
                force+=I(0,h[j].mag())*float(old.flat[j])
                contracted+=I(0,c[j].mag())*float(u.flat[j])
                if min((j//22-site)%L,(site-j//22)%L)>s and c[j].mag()>S//10**14:
                    observed_fringe=True
            self.assertLess((force+contracted).u,pt(float(u.flat[row])).l)
        self.assertTrue(observed_fringe)

    def test_fields(self):
        x,u,log=certify.evolve(128,2,fields=True)
        self.assertEqual(log['status'],'certified')
        self.assertLess(u.max(),2e-12)
        _,_,r=certify.evolve(128,2,fields=True,window=1)
        # A radius-one inverse also works on 128/2 with field weights.
        self.assertEqual((r['status'],r['accepted']),('certified',2))
        a=start(128)
        y,_=o.propose(a,.02)
        data,info=check(a,y,Q(1,50),1,np.zeros_like(a),1e-22)
        self.assertIsNone(data)
        self.assertEqual((info['status'],info['reason']),('undecided','outer_radius'))

    def test_isolate(self):
        from isolate import diagonal
        for L in (128,512,8192):
            self.assertEqual(diagonal(L,Q(1,100))[0],'at_most_one')
            self.assertEqual(diagonal(L,Q(3,8))[0],'undecided')
        x,u,a=certify.evolve(32,16,unique=True)
        self.assertEqual((a['status'],a['reason'],a['accepted']),('undecided','uniqueness',11))
        _,_,a=certify.evolve(128,32,unique=True)
        self.assertTrue(a['unique_in_sector'])
        x,u,b=certify.evolve(32,4,unique=True)
        self.assertEqual((b['status'],b['accepted'],b['reason']),('undecided',2,'uniqueness'))
        self.assertFalse(b['unique_in_sector'])
        self.assertEqual(b['attempts'][0]['steps'][2]['component']['status'],'certified')
        self.assertEqual(o.digest(x),b['attempts'][0]['steps'][1]['component']['output_hash'])

    def test_shaped(self):
        from field_boxes import shaped
        from slot_bound import bounds
        x=start(32)
        y,_=o.propose(x,.0025)
        old=np.full_like(x,1e-14)
        u,a=shaped(x,y,Q(1,400),6,old,20.,3.)
        self.assertTrue(a['pass_slots'])
        self.assertLess(a['jump_upper'],a['budget_lower'])
        self.assertLessEqual(o.jump(x,y,Q(1,400))['jump'],a['jump_upper'])
        u[0,8]=1.
        self.assertFalse(bounds(x,y,old,u,Q(1,400))['pass_slots'])
