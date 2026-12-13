"""Audit the archived run after all decisions. Do not feed this into the solver."""
from slot_bound import o,np,Q,bounds
from spatial import seed_bound,weights,start
import json
D=o.ROOT/'results'
def result(stem):return json.loads((D/(stem+'.json')).read_bytes())
def require(v,label):
    if not v:raise ValueError(label)
a=result('validated8192')
b=result('tail6_12_20')
require(a['status']==b['status']=='certified' and a['accepted']==b['accepted']==8,'completion')
require(b['source_sha256']==o.hashlib.sha256((D/'field_boxes.json').read_bytes()).hexdigest(),'prefix')
c=[r for r in result('field_boxes') if r['L']==8192][:6]+b['steps'][6:]
L=8192
w=weights(L)
x=start(L)
old=np.nextafter(np.broadcast_to(w*seed_bound(x,w),x.shape),np.inf)
z=np.load(o.BASE/'base/states/L8192_N8.npy')
require(o.digest(x)==a['initial_hash'] and np.array_equal(x,z[0]),'initial')
rows=a['attempts'][0]['steps']
require(len(rows)==8 and len(c)==8,'length')
for i,(row,other) in enumerate(zip(rows,c),1):
    r=row['fields']
    require(row['gate']['status']=='numerical' and r['status']==other['status']=='certified','status')
    require(all(r[k]==other[k] for k in ('old_hash','input_hash','new_hash','output_hash','A_hash','q','s','radii','out')),'restart')
    require(r['k']=='1/200' and r['q']<1 and r['s']==(8 if i<=6 else 12),'step')
    y=z[i]
    new=np.broadcast_to(np.array(r['radii']),x.shape).copy()
    require([o.digest(v) for v in (x,y,old,new)]==[r[t+'_hash'] for t in ('input','output','old','new')],'hash')
    d=bounds(x,y,old,new,Q(1,200))
    require(d['pass_slots'] and d['slots_upper']==b['steps'][i-1]['slots_upper'],'slots')
    print(i,r['s'],r['q'],d['jump_upper'],d['budget_lower'],d['max_observation_error'])
    x,old=y,new
for stem in ('validated8192','tail6_12_20'):
    with np.load(D/(stem+'.npz')) as file:
        require(np.array_equal(x,file['center']) and np.array_equal(old,file['radius']),'stored output')
print('PASS eight steps from scratch vs split run, centers vs unfiltered baseline, all radius links and seven slot bounds')
