"""Convergence against the separate reference and fixed-discretization self-tests."""
import argparse
from experiment import BASE, T, COLUMNS, sample, constraints, csv, np, rms, obs, start, write, Path
from evolve import CASES,SPACE,TIME,JOINT,FIXED

VOL=(2*np.pi)**3


def measure(y):
    c=constraints(y)
    F=np.linspace(0,2*np.pi,len(y),endpoint=False)
    m=np.hypot(c[:,1],c[:,2])
    if np.max(abs(c[:,3]))!=0: raise ValueError('Mz')
    h=2*np.pi/len(y)
    linkx=(np.sin(2*h*y[:,7])+np.sin(2*h*np.roll(y[:,7],1)))/(4*h)
    linky=np.sin(2*h*y[:,8])/(2*h)
    d=np.hypot(c[:,1]-linkx*c[:,4],c[:,2]-linky*c[:,4])
    tr=y[:,0]+y[:,1]
    mineig=np.minimum(y[:,2],.5*(tr-np.hypot(y[:,0]-y[:,1],2*y[:,3])))
    return dict(H_rms=rms(c[:,0]), H_L2=VOL**.5*rms(c[:,0]), H_max=float(np.max(abs(c[:,0]))),
        M_rms=rms(m), M_L2=VOL**.5*rms(m), M_max=float(m.max()),
        D_rms=rms(d), D_max=float(d.max()), G_mean=float(np.mean(abs(c[:,4]))),
        G_max=float(np.max(abs(c[:,4]))), primary=rms(np.max(abs(y[:,15:18]),axis=1)),
        H_constant=VOL*float(c[:,0].mean()), H_sin=VOL*float(c[:,0]@np.sin(F))/len(y),
        My_cos=VOL*float(c[:,2]@np.cos(F))/len(y),
        min_metric=mineig.min(), min_lapse=y[:,4].min())


def series(rows,defs,target):
    out=[]
    for name,cases in defs:
        prev=None
        for L,N in cases:
            r=rows[L,N]
            s={'sweep':name,'L':L,'N':N,'k_over_h':r['ratio']}
            for key in ('obs','rms','worst_obs9','worst_obs_quarters','H_rms','H_max','M_rms','M_max','primary','H_constant',
                        'all_H_rms_peak','all_H_peak','all_M_rms_peak','all_M_peak','mid_G_mean_peak'):
                v=r[key]
                s[key]=v
                s['order_'+key]=np.log2(abs(prev[key]/v)) if prev and v and prev[key] else ''
            out.append(s)
            prev=r
    write(target,out)


def run(cache,out):
    reference=BASE/'reference'
    final=np.load(reference/'solution.npy')
    rhs=np.load(reference/'rhs0.npy')
    ref_time=np.load(reference/'times.npy')
    dense=np.load(reference/'dense.npy',mmap_mode='r')
    if not np.array_equal(dense[::64],ref_time):raise ValueError('dense')
    if not np.allclose(final,ref_time[-1],rtol=0,atol=1.e-14):raise ValueError('times')
    cases,bytime,errors,logs,uniform,peaks,quarters={},[],[],[],[],[],[]
    out.mkdir(exist_ok=True,parents=True)
    ref={}
    def states(L,N):
        return np.load(cache/f'L{L}_N{N}.npy',mmap_mode='r')
    def key(L,N):return dict(L=L,N=N)
    for L,N in CASES:
        z=states(L,N)
        if not np.array_equal(start(L),z[0]): raise ValueError('initial')
        h,k=2*np.pi/L,T/N
        with open(cache/f'L{L}_N{N}.csv') as stepfile:
            s=list(csv.DictReader(stepfile))
        if not (len(s)==N and all(float(t['residual'])<=float(t['tolerance']) for t in s)):
            raise ValueError('step residual')
        logs.extend({**key(L,N),**t} for t in s)
        if L not in ref:ref[L]=np.stack([sample(y,L) for y in ref_time])
        err=z[-1]-ref[L][-1]
        for j,c in enumerate(COLUMNS):
            errors.append(dict(L=L,N=N,component=c,rms=rms(err[:,j]),max=float(np.max(abs(err[:,j])))))
        err9=[]
        for a in range(9):
            b,r=divmod(a*N,8)
            e=(z[b] if not r else (1-r/8)*z[b]+r/8*z[b+1])-ref[L][a]
            err9.append(obs(e))
            uniform.append(dict(L=L,N=N,t=T*a/8,cell=min(b,N-1),fraction=1 if b==N else r/8,
                                obs=err9[-1],rms=rms(e)))
        mm=[]
        qerrors=[]
        stride,rem=divmod(len(dense)-1,4*N)
        if rem:raise ValueError('time sample')
        for a in range(4*N+1):
            b,r=divmod(a,4)
            state=z[b] if not r else (1-r/4)*z[b]+r/4*z[b+1]
            e=state-sample(dense[a*stride],L)
            qerrors.append(obs(e))
            quarters.append(dict(L=L,N=N,t=k*a/4,cell=min(b,N-1),fraction=1 if b==N else r/4,
                                 obs=qerrors[-1],rms=rms(e)))
        for a in range(2*N+1):
            b=a//2
            y=z[b] if a%2==0 else .5*(z[b]+z[b+1])
            q=measure(y)
            mm.append(q)
            bytime.append(dict(L=L,N=N,t=k*a/2,position='mid' if a%2 else 'node',**q))
        def peak(q,sub=slice(None)):
            return max(abs(u[q]) for u in mm[sub])
        part=constraints(z[-1])
        for j,name in enumerate(['H','Mx','My','Mz','G']):
            i=int(np.argmax(abs(part[:,j])))
            peaks.append(dict(L=L,N=N,component=name,index=i,x=i*h,signed_value=part[i,j]))
        if (L,N) in [(32,128),(256,128),(8192,1),(8192,16),(2048,64)]:
            # Final state plus absolute and signed residuals can be reconstructed at every site.
            np.savez_compressed(out/f'endpoint_{L}_{N}.npz',y=z[-1],c=part,error=err)
        cases[L,N]=dict(L=L,N=N,h=h,k=k,ratio=k/h,rms=rms(err),obs=obs(err),
            worst_obs9=max(err9),worst_obs_quarters=max(qerrors),obs_over_h2k2=obs(err)/(h*h+k*k),
            init_error=obs(z[0]-ref[L][0]),rhs_error=rms(np.load(cache/f'rhs{L}.npy')-sample(rhs,L)),
            **mm[-1],nodes_G_peak=peak('G_max',slice(None,None,2)),
            mid_G_mean_peak=peak('G_mean',slice(1,None,2)),
            all_H_peak=peak('H_max'),all_M_peak=peak('M_max'),
            all_H_rms_peak=peak('H_rms'),all_M_rms_peak=peak('M_rms'),
            all_H_constant_peak=peak('H_constant'),all_H_sin_peak=peak('H_sin'),
            all_My_cos_peak=peak('My_cos'),all_primary_peak=peak('primary'),
            min_q_all=min(t['min_metric'] for t in mm),min_N_all=min(t['min_lapse'] for t in mm),
            max_res=max(float(t['residual']) for t in s),max_iter=max(int(t['iterations']) for t in s))
    for name,rows in [('cases',list(cases.values())),('constraints',bytime),('components',errors),
                      ('steps',logs),('times',uniform),('peak_sites',peaks),('quarters',quarters)]:
        write(out/(name+'.csv'),rows)
    series(cases,[('space_N128',SPACE),('time_L8192',TIME),('diagonal',JOINT),
                  ('time_L256',FIXED),('time_L2048',[(2048,n) for n in (4,8,16,32,64)]),
                  ('space_N4',[(l,4) for l in (128,256,512,1024,2048,4096,8192)]),
                  ('growing_ratio',[(32*n*n,n) for n in (1,2,4,8,16)]),
                  ('growing_ratio_fast',[(128*n*n,n) for n in (1,2,4,8)]),
                  ('growing_ratio_high',[(512*n*n,n) for n in (1,2,4)]),
                  ('decreasing_ratio',[(32*n,n*n) for n in (1,2,4,8)])],out/'orders.csv')
    # Difference with the next finer temporal solution at the same L.
    # This cancels the leading spatial bias, even in the spatial error floor.
    deltas=[]
    for L in (256,2048,8192):
        prev=None
        for N in (1,2,4,8,16,32,64):
            if (L,N) not in cases or (L,N*2) not in cases:continue
            u,v=states(L,N)[-1],states(L,2*N)[-1]
            d=constraints(u)-constraints(v)
            a=dict(L=L,N=N,obs=obs(u-v),rms=rms(u-v),H_rms=rms(d[:,0]),
                   H_max=float(abs(d[:,0]).max()),M_rms=rms(np.linalg.norm(d[:,1:4],axis=1)))
            for key in ('obs','rms','H_rms','H_max','M_rms'):
                a['order_'+key]=np.log2(prev[key]/a[key]) if prev else ''
            prev=a
            deltas.append(a)
    write(out/'self_time.csv',deltas)
    for L,N in SPACE+TIME+JOINT:
        c=cases[L,N]
        print(L,N,' '.join(f'{q}={c[q]:.6g}' for q in
            ('ratio','obs','H_rms','H_max','M_rms','nodes_G_peak')))
    print('runs',len(cases),'steps',len(logs),'constraint samples',len(bytime))
    return cases

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('cache',type=Path)
    p.add_argument('--out',type=Path,default=BASE/'results')
    a=p.parse_args()
    run(a.cache,a.out)
