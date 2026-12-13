import certify,online,json,time
logs=[]
for L,N in [(32,1),(32,4),(64,4),(128,4),(128,32),(256,16),(256,32)]:
    t=time.perf_counter()
    x,u,r=certify.evolve(L,N,unique=True)
    r['wall_seconds']=time.perf_counter()-t
    logs.append(r)
    q=[s['isolation']['q'] for s in r['attempts'][0]['steps'] if 'isolation' in s and s['isolation']['q'] is not None]
    print(L,N,r['status'],r['reason'],r['accepted'],max(q,default=None),r['max_component_radius'],r['wall_seconds'],flush=True)
    (online.ROOT/'results/uniqueness.json').write_text(json.dumps(logs,indent=2,allow_nan=False)+'\n')
