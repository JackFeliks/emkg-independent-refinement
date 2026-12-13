"""One plain solve for the same total number of attempted timesteps."""
import csv,subprocess,sys,json
from benchmark import table,D,o

rows=list(csv.DictReader((D/'runs.csv').open()))
steps=list(csv.DictReader((D/'steps.csv').open()))
out=[]
for r in rows:
    if r['mode']!='retry' or int(r['attempts'])==1:continue
    L,n=r['L'],r['initial_N']
    total=sum(all(s[v]==r[v] for v in ('mode','L','initial_N')) for s in steps)
    b,_,log=json.loads(subprocess.check_output([sys.executable,'-B',str(o.ROOT/'benchmark.py'),L,str(total),'baseline']))
    if b['status']!='unfiltered' or len(log)!=total:raise ArithmeticError('comparison')
    row=dict(L=L,N0=n,final_N=r['N'],plain_N=total)
    for name in ('seconds','peak_MiB','iterations','factors','obs','obs_max','H_rms','H_max','M_rms','M_max','G_rms','G_max','ratio','pair_residual','state_sha'):
        row['retry_'+name]=r[name]
        row['plain_'+name]=b[name]
    out.append(row)
    print(L,n,total,float(r['obs']),b['obs'],flush=True)
    table('matched_steps',out)
