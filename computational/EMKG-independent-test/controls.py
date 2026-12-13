"""Compare independent constraint implementations and change the Newton iteration."""
from experiment import simulate, constraints, obs, np, Path
import argparse

def main(exe,cache):
    for j in (7,18):
        spike=np.zeros((17,22))
        spike[0,j]=1
        if abs(obs(spike)-np.sqrt(2/17))>1.e-14:raise ValueError('edge counted at wrong sites')
    def endpoint(L,N):
        return np.load(cache/f'L{L}_N{N}.npy',mmap_mode='r')[-1].copy()
    # Restrict the lapse and shift only to evaluate the physical derivatives.
    # This never overwrites a trajectory. Include a grid-frequency perturbation.
    for a in (0.,1.e-4):
        z=endpoint(256,8)
        z[:,4]=1
        z[:,5:7]=z[:,15:18]=0
        z[::2,0]+=a
        z[1::2,0]-=a
        c=constraints(z)[:,:3]
        for repair in (1,0):
            f=simulate(exe,z,1,T=1.e-6,repair=repair)[0]
            e=np.max(abs(c+f[:,15:18]),axis=0)
            print(f'grid perturbation {a:g}, repair {repair}, max discrepancies H Mx My',*map('%.8g'.__mod__,e))
            if repair and max(e)>1.e-9:raise ValueError('frame derivative identity')
            if not repair and a and e[0]<.01:raise ValueError('roughness control invisible')
    for L,N in [(256,8),(8192,1),(512,128)]:
        z=np.load(cache/f'L{L}_N{N}.npy',mmap_mode='r')
        # Recompute with each Jacobian refreshed and lower additive tolerance.
        # The floating-point k/h^2 allowance is kept in both runs.
        w=simulate(exe,z[0],N,tol=2.e-15,refresh=1)[1]
        a=obs(w[-1]-z[-1])
        b=np.max(abs(constraints(w[-1])-constraints(z[-1])),axis=0)
        print(f'full Newton L={L} N={N}, endpoint change obs {a:.8g}, H Mx My Mz G',*map('%.8g'.__mod__,b))
        if a>1.e-8 or max(b)>1.e-6:raise ValueError('solver sensitivity')
    print('PASS variational identity, omitted repair control, full Newton comparison')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('exe')
    p.add_argument('cache',type=Path)
    args=p.parse_args()
    main(args.exe,args.cache)
