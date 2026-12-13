import unittest, math, json, csv, hashlib
import numpy as np
from fractions import Fraction as Q
import online as o
from experiment import start
import certify,spatial,component,windows,homogeneous as hom
from rigorous import I,pt,S,box
import random

class Intervals(unittest.TestCase):
    def test_exact(self):
        def contains(a,q):
            self.assertTrue(Q(a.l,S)<=q<=Q(a.u,S))
        gen=random.Random(12)
        for _ in range(120):
            a,b,c,d=sorted(Q(gen.randint(-500,500),71) for i in range(4))
            x=I(pt(a).l,pt(b).u)
            y=I(pt(c).l,pt(d).u)
            for u in (a,b,(a+b)/2):
                for v in (c,d,(c+d)/2):
                    contains(x+y,u+v)
                    contains(x-y,u-v)
                    contains(x*y,u*v)
                    if c*d>0:contains(x/y,u/v)
                    contains((x**2).sqrt(),abs(u))
        with self.assertRaises(ArithmeticError):pt(1)/box(0,1)

    def test_homogeneous(self):
        D=o.ROOT/'results'
        records=json.loads((D/'homogeneous.json').read_text())
        e=0
        x=hom.start
        for a in records:
            z=hom.check(tuple(map(Q,a['center_x'])),tuple(map(Q,a['center_y'])),Q(a['k']),a['e'],a['r'])
            self.assertEqual(z,{k:a[k] for k in z})
            if a['trial']=='chain':
                self.assertEqual(a['e'],e)
                self.assertEqual(tuple(map(Q,a['center_x'])),x)
                self.assertEqual(z['status'],'certified')
                e,x=z['out'],tuple(map(Q,z['center_y']))
        self.assertLess(e/S,1.1e-13)
        self.assertEqual(sum(r['trial']=='chain' for r in records),32)
        self.assertEqual(sum(r['status']=='certified_root_outside_jump' for r in records),5)
        self.assertEqual(sum(r['trial']=='sign' and r['status']=='undecided' for r in records),1)

    def test_rounding(self):
        x=np.zeros((8,22))
        x[:,:3]=1e6
        x[:,4]=1
        x[:,11:14]=-1
        y,s=o.propose(x,1e-9)
        p=o.assess(x,y,Q(1,10**9))
        print('rounding control',s['delta_residual'],s['tolerance'],p['pair_residual'],p['ratio'])
        self.assertLess(s['delta_residual'],s['tolerance'])
        self.assertEqual(p['guard'],'within')
        self.assertEqual(p['reason'],'pair_residual')
        self.assertGreater(p['pair_residual'],200*s['tolerance'])
        self.assertEqual(o.run(x,1,'stop',T='1e-9')['steps'],0)

    def test_bad_pair_and_chart(self):
        x=start(16)
        z=spatial.validate(x,x,spatial.weights(16),0.,1e-10,Q(1,400))
        self.assertEqual((z['status'],z['reason']),('undecided','inclusion'))
        z=spatial.validate(x,x,spatial.weights(16),0.,20.,Q(1,400))
        self.assertEqual(z['status'],'undecided')
        x[0,8]=float.fromhex('0x1p-300')
        self.assertEqual(o.assess(x,x,Q(1,100))['status'],'undecided')

    def test_stationary(self):
        x=np.zeros((16,22))
        x[:,[0,1,2,4]]=1
        y,err,r=certify.evolve(16,2,initial=x)
        self.assertEqual(r['status'],'certified')
        self.assertTrue(np.array_equal(x,y))
        self.assertGreater(err.min(),0)

    def test_retry(self):
        x,err,r=certify.evolve(128,1,limit=1)
        self.assertEqual(r['status'],'certified')
        a,b=r['attempts']
        self.assertEqual(a['accepted'],0)
        self.assertEqual(a['steps'][0]['window']['status'],'certified_root_outside_jump')
        self.assertEqual(b['accepted'],2)
        self.assertEqual(a['initial_hash'],b['initial_hash'])
        self.assertLess(err.max(),4e-12)
        with np.load(o.ROOT/'results/validated128.npz') as z:
            self.assertTrue(np.array_equal(z['center'],x))
            self.assertTrue(np.array_equal(z['radius'],err))

    def test_fail_closed(self):
        x,err,r=certify.evolve(128,2,window=0)
        self.assertEqual((r['status'],r['accepted']),('undecided',0))
        self.assertTrue(np.array_equal(x,start(128)))

    def test_matrix(self):
        def table(f):
            with (o.ROOT/'results'/f).open() as f:return list(csv.DictReader(f))
        raw={(r['L'],r['N'],r['step']):r for r in table('steps.csv') if r['mode']=='baseline'}
        self.assertEqual(len(raw),1017)
        self.assertEqual(sum(r['guard']=='above' for r in raw.values()),9)
        self.assertTrue(all(float(r['pair_residual'])<=float(r['tolerance']) for r in raw.values()))
        a=table('runs.csv')
        self.assertEqual(sum(r['mode']=='stop' and r['status']=='rejected' for r in a),8)
        direct={(r['L'],r['N']):r for r in a if r['mode']=='baseline'}
        for r in a:
            if r['mode']=='retry':
                self.assertEqual(r['state_sha'],direct[r['L'],r['N']]['state_sha'])
                self.assertLess(float(r['final_run_ratio']),1)
        cost=table('matched_steps.csv')
        self.assertEqual(len(cost),8)
        self.assertTrue(all(float(r['plain_obs'])<float(r['retry_obs']) for r in cost))

if __name__=='__main__':unittest.main()
