"""Small falsification tests using copies of witness data. No files are modified."""
from dataset import radii, read_json
from verify import chart, energy, integers, jump, rows, state


def reject(reason,fn,*args):
    try:
        fn(*args)
    except ValueError as exc:
        if reason not in str(exc):
            raise
        print('Rejected:',str(exc))
        return
    raise RuntimeError(f'missed corruption: {reason}')


if __name__ == '__main__':
    packet = read_json('witness')[0]
    summary = read_json('summary')[0]
    old,u,_,_ = radii(1)
    summary['image16'] -= 1
    reject('rounded row maxima',rows,1,packet,u,summary)
    packet['S'][9] -= 1
    reject('energy packet',energy,'S1',packet['S'])
    x,y = integers(state(0)),integers(state(1))
    guard = packet['guard']
    guard[9] = guard[7]
    reject('strict jump bound',jump,x,y,guard,old,u)
    x[0] = (old[0],) + x[0][1:]
    reject('chart at site 0',chart,x,old)
