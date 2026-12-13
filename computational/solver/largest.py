"""One step only, not a validation of all eight steps."""
import json,resource,sys
import windows,component
from online import ROOT
records=[]
for method,rows in [('component',component.run(8192,8,1)[2]),('window',windows.run(8192,8,8,1,True))]:
    records.append(dict(method=method,**rows[0]))
rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024**2 if sys.platform=='darwin' else 1024)
print('process peak MiB',rss)
(ROOT/'results/large.json').write_text(json.dumps(dict(peak_MiB=rss,steps=records),indent=2)+'\n')
