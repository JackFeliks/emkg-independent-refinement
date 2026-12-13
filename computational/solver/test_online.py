import unittest
import numpy as np
from fractions import Fraction as Q
import online as o
from experiment import start, simulate

class Online(unittest.TestCase):
    def test_gate(self):
        x=start(128)
        stop=o.run(x,1,'stop')
        self.assertEqual((stop['status'],stop['steps']),('rejected',0))
        self.assertTrue(np.array_equal(x,stop['state']))
        trial=o.run(x,1,'retry')
        self.assertEqual((trial['status'],trial['N']),('numerical',2))
        _,z,_=simulate(o.BASE/'solver',x,2)
        self.assertTrue(np.array_equal(trial['state'],z[-1]))
        self.assertTrue(np.array_equal(x,start(128)))
        self.assertEqual(o.run(x,1,'retry',limit=0)['status'],'undecided')

    def test_equation(self):
        x=start(32)
        d=o.assess(x,x,Q(1,25))
        self.assertEqual((d['ratio'],d['reason']),(0,'pair_residual'))
        y,_=o.propose(x,.04)
        y[0,21]+=1e-5
        self.assertEqual(o.assess(x,y,Q(1,25))['reason'],'pair_residual')
        self.assertEqual(o.run(x,1,'stop',cap=1)['status'],'nonconvergence')

    def test_domain(self):
        for j,v in [(3,1.1),(2,0),(4,-1),(5,1.1),(6,1)]:
            x=start(16)
            x[1,j]=v
            self.assertEqual(o.run(x,2,'stop')['status'],'rejected')
        x=start(16)
        x[0,0]=np.nan
        self.assertEqual(o.run(x,2,'stop')['status'],'undecided')

    def test_slots(self):
        for col,slot,factor in [(3,0,2**.5),(14,1,2**.5),(8,6,1),(10,5,1),(18,4,1)]:
            x=start(32)
            y=x.copy()
            y[0,col]+=1
            r=o.jump(x,y,Q(1,25))
            self.assertAlmostEqual(r[o.guard.LABELS[slot]],factor/(np.pi/16 if slot in (6,5) else 1))
            if col==3:
                self.assertAlmostEqual(r['rough_X'],factor*16/np.pi)
                self.assertAlmostEqual(r['centered_X'],factor*8/np.pi)
            self.assertEqual(r['guard'],'above')

if __name__=='__main__': unittest.main()
