"""Post-run regression tests. Run in the source packet or a fresh reproduction."""
from experiment import csv, np, BASE, constraints, obs, sample, T
from evolve import CASES
from analyze import measure

def check(ok,what):
    if not ok: raise ValueError(what)

def read(name,where='results'):
    with open(BASE/where/(name+'.csv')) as f:return list(csv.DictReader(f))

def key(r):
    return int(r['L']),int(r['N'])

def close(a,b):
    return np.allclose(a,b,rtol=1.e-8,atol=2.e-11)

def main():
    cases={key(r):r for r in read('cases')}
    check(set(cases)==set(CASES) and len(cases)==37,'grids')
    logs=read('steps')
    c=read('constraints')
    q=read('quarters')
    check(len(logs)==sum(N for L,N in CASES)==1017,'log count')
    check(len(c)==2071 and len(q)==4105,'sample count')
    for r in logs:
        check(0<=float(r['residual'])<=float(r['tolerance'])<1.e-8,'residual')
    for pair,r in cases.items():
        L,N=pair
        check(all(np.isfinite(float(x)) for x in r.values()),'finite fields')
        check(float(r['min_q_all'])>0 and float(r['min_N_all'])>0,'metric domain')
        a=[s for s in c if key(s)==pair]
        b=[s for s in q if key(s)==pair]
        check(len(a)==2*N+1 and len(b)==4*N+1,'sample coverage')
        check(close([float(s['t']) for s in a],np.linspace(0,T,2*N+1)),'time grid')
        check(float(a[0]['G_max'])<1.e-12 and float(r['nodes_G_peak'])<1.e-9,'node Gauss')
        for field in ('H_rms','H_max','M_rms','M_max','D_max','G_max'):
            check(close(float(r[field]),float(a[-1][field])),'endpoint '+field)
        check(close(float(r['obs']),float(b[-1]['obs'])),'endpoint snapshot')
        check(close(float(r['worst_obs_quarters']),max(float(s['obs']) for s in b)),'peak')
    print(f'PASS {len(cases)} parameter pairs, {len(logs)} nonlinear solves, {len(c)} constraint samples, {len(q)} field samples')
    for name in ['ratio','max_res','nodes_G_peak','mid_G_mean_peak','min_q_all','min_N_all']:
        vals=[float(r[name]) for r in cases.values()]
        print(f'{name} range {min(vals):.8g} to {max(vals):.8g}')
    orders=read('orders')
    keys=['obs','worst_obs_quarters','H_rms','H_max','M_rms','M_max']
    print('Last log2 ratios for',' '.join(keys))
    for sweep in ['space_N128','time_L8192','diagonal','growing_ratio','growing_ratio_high','decreasing_ratio']:
        rows=[r for r in orders if r['sweep']==sweep]
        a,b=rows[-2:]
        p=[np.log2(float(cases[key(a)][x])/float(cases[key(b)][x])) for x in keys]
        check(close(p,[float(b['order_'+x]) for x in keys]),'orders')
        print(sweep,*[f'{s:.6f}' for s in p])
        check(abs(p[0]-2)<.06,'endpoint rate')
        if sweep in ('space_N128','time_L8192','diagonal'):
            check(max(abs(s-2) for s in p)<.1,'resolved rate')
    for L in (256,2048,8192):
        last=[r for r in read('self_time') if int(r['L'])==L][-1]
        check(abs(float(last['order_obs'])-2)<.03,'temporal differences')
    final=np.load(BASE/'reference/solution.npy')
    for L,N in ((32,128),(256,128),(8192,1),(8192,16),(2048,64)):
        r=cases[L,N]
        with np.load(BASE/f'results/endpoint_{L}_{N}.npz') as raw:
            y=raw['y']
            check(y.shape==(L,22) and close(y-sample(final,L),raw['error']),'endpoint data')
            check(close(obs(raw['error']),float(r['obs'])),'endpoint obs')
            check(close(constraints(y),raw['c']),'pointwise residuals')
            for name,val in measure(y).items():
                check(close(float(r[name]),val),name)
    print('PASS 5 full endpoint arrays, re-evaluated site constraints and field errors')
    for name in ('space','time'):
        check(float(read(name,'reference')[-2]['max_abs'])<1.e-10,'reference '+name)
    cov=read('covariant','reference')[-1]
    check(all(float(cov[x])<1.e-7 for x in ['Einstein','Maxwell','KG','harmonic']),'4D')
    check(min(float(cov[x]) for x in ['reversed_stress','reversed_current'])>1,'4D sign controls')
    print('PASS continuum refinement and spacetime equation checks')
    target=-(2*np.pi)**3/16
    for case in ('varying','fixed','wrong_driver'):
        r=[x for x in read('one_step','cubic') if x['case']==case][-1]
        check(abs(float(r['integral_C_over_k3'])-target)<1.e-10 and
              abs(float(r['local_order'])-3)<1.e-8,'cubic')
    rows=read('fixed_time','cubic')
    check(sum(int(r['steps'])==256 and abs(float(r['order_C'])-2)<1.e-5 for r in rows)==3,'fixed time')
    for fname in ['results/bandtest.txt','results/calculus.txt','results/controls.txt',
                  'reference/summary.txt','cubic/checks.txt','cubic/continuation.txt','cubic/existence.txt']:
        check('PASS' in (BASE/fname).read_text(),fname)
    check('All diagnostic checks passed' in (BASE/'diagnostics/check.txt').read_text(),'site')
    print('PASS homogeneous cubic, repeated steps, branch check log and test logs')
    print('PASS numerical regression checks. Thresholds describe these test cases only.')
if __name__=='__main__':main()
