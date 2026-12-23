"""Portable CLI tests. Optional reference compares the 8-argument raw interface."""
from pathlib import Path as P
from tempfile import TemporaryDirectory
import subprocess as sp, json,io,csv,sys
import numpy as np
root=P(__file__).resolve().parents[1]
exe=root/'build/emkg-run'
counter=0
def call(*args,code=0):
    global counter
    p=sp.run([exe,*map(str,args)],capture_output=True,text=True)
    assert p.returncode==code and (code==1 or not p.stderr),(args,p.returncode,p.stderr[:120])
    counter+=1
    return p.stdout
def go(d):
    x=d/'x.npy'; y=d/'y.npy'; z=d/'z.npy'; u=d/'u.npy'; path=d/'path.npy'
    call('seed',32,1,'--out',x)
    a=np.load(x)
    assert a.shape==(32,22)
    call('seed',32,1,'--out',x,code=1)
    call('seed',7,1,'--out',y,code=1)
    call('stop',32,1,'--T','1/0',code=1)
    call('stop',32,1,'--T','0',code=1)
    call('stop',31,1,'--input',x,code=1)
    call('stop',32,1,'--cap','0','--cap','1',code=1)
    for j,w,f,r in [(3,1.1,'rejected','x_metric'),(2,0,'rejected','x_metric'),(4,-1,'rejected','x_lapse'),(5,1.1,'rejected','x_timelike'),(6,1,'rejected','x_timelike'),(0,np.nan,'undecided','x_nonfinite')]:
        b=a.copy();b[1,j]=w;np.save(z,b)
        q=json.loads(call('stop',32,2,'--input',z,'--out',y,code=2))
        assert not y.exists() and (q['status'],q['reason'])==(f,r)
    q=json.loads(call('assess',32,1,'--pair',x,code=2))
    assert q['reason']=='pair_residual' and q['ratio']==0
    q=json.loads(call('stop',32,1,'--out',y))
    assert q['status']=='numerical'
    assert json.loads(call('enclose',32,1,'--pair',y))['status']=='within'
    b=np.load(y);b[0,21]+=1e-5;np.save(z,b)
    assert json.loads(call('assess',32,1,'--pair',z,code=2))['reason']=='pair_residual'
    assert json.loads(call('enclose',32,1,'--pair',z,code=2))['status']=='above'
    q=json.loads(call('retry',128,1,'--limit',0,'--out',u,code=2))
    assert q['reason']=='retry_budget' and not u.exists()
    q=json.loads(call('retry',128,1,'--path',path,'--out',u))
    assert q['steps']==2 and q['attempts'][0]['reason']=='jump'
    assert np.load(path).shape==(3,128,22) and np.array_equal(np.load(path)[-1],np.load(u))
    call('stop',128,2,'--out',d/'fresh.npy')
    assert np.array_equal(np.load(u),np.load(d/'fresh.npy'))
    for cap in [0,1]:
        assert json.loads(call('validate',8,1,'--cap',cap,code=2))['status']=='unresolved'
    call('stop',8,1,'--T','1/3200','--out',d/'v.npy')
    q=json.loads(call('contract',8,1,'--T','1/3200','--pair',d/'v.npy'))
    assert q['local_unique'] and q['guard_within'] and q['image_upper']<q['radius'][0]
    assert not json.loads(call('contract',8,1,'--T','1/3200','--pair',d/'v.npy','--radius','1e-20',code=2))['local_unique']
    txt=call('validate',8,2,'--T','1/400')
    assert json.loads(txt.splitlines()[-1])['seed']=='projected'
    a.astype('<f8').tofile(d/'raw')
    for repair,refresh in [(0,1),(0.375,3),(1,4)]:
        out=d/f'raw{repair}'
        args=['32','4','0.04',str(d/'raw'),str(out),'3e-14',str(repair),str(refresh)]
        rows=list(csv.DictReader(io.StringIO(call(*args))))
        raw=np.fromfile(out,dtype='<f8').reshape((6,32,22))
        assert len(rows)==4 and np.isfinite(raw).all() and np.array_equal(raw[1],a)
        assert all(float(r['residual'])<=float(r['tolerance']) for r in rows)
        if 'reference' in sys.argv:
            args[4]=str(d/'original')
            sp.run([root/'checks/ref/solver/build/solver',*args],check=True,capture_output=True)
            ref=np.fromfile(args[4],dtype='<f8').reshape(raw.shape)
            assert np.array_equal(ref[0],raw[0]) and abs(ref-raw).max()<1e-11
            print('raw evolution max difference',repair,refresh,abs(ref-raw).max())
with TemporaryDirectory() as d:go(P(d))
print('PASS',counter,'CLI calls')
