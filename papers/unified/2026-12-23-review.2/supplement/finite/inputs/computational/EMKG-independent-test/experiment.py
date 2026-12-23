"""Independent evolution benchmark. All arrays use physical, unscaled tensor components."""
from pathlib import Path
import math
import csv
import subprocess
import io
import tempfile
import numpy as np
from diagnostics.site import constraints

BASE = Path(__file__).resolve().parent
T = .04
COLUMNS = 'qxx qyy qzz qxy lapse shiftx shifty Ax Ay re im piXX piYY piZZ piXY s rx ry Ex Ey p1 p2'.split()


def start(L, project=True):
    # Reconstruct the constrained datum directly. For Kyy=Kzz=-1/2,
    # piXX=1 and piYY=piZZ=1/2-Kxx. Kxy=piXY solves M_y=0.
    h = 2*np.pi/L
    x = h*np.arange(L)
    B = 1+np.sin(x)
    dc = np.cos(x)
    y = np.zeros((L,22))
    y[:,[0,1,2,4,9,11,20]] = 1
    y[:,8] = B
    y[:,18] = 1+np.sin(x+.5*h)
    y[:,21] = -.5*dc
    y[:,14] = -.5*B**2
    rho = .5*(B**2 + 1 + .25*dc**2 + 1 + dc**2 + 4*B**2)
    y[:,12] = y[:,13] = .25+.5*rho+y[:,14]**2
    if project:
        # Change only p_im, and only at time zero. J(1,0) = (0,1).
        y[:,21] = -.5*(y[:,18]-np.roll(y[:,18],1))/h
    return y


def sample(y,L):
    """Fourier sampling for a smooth continuum profile.
    A_x uses the line average and E^x the outgoing edge midpoint.
    On a resolved smooth reference the Nyquist coefficient is negligible.
    """
    n = len(y)
    m = np.rint(np.fft.fftfreq(n)*n).astype(int)
    coeff = np.fft.fft(y,axis=0)/n
    phase = np.exp(1j*np.pi*m/L)
    coeff[:,7] *= phase*np.sinc(m/L)
    coeff[:,18] *= phase
    out = np.zeros((L,22),complex)
    np.add.at(out, m%L, coeff)
    return np.fft.ifft(out,axis=0).real*L


def simulate(exe,y,N,T=T,tol=3e-14,repair=1.,refresh=4):
    L=len(y)
    with tempfile.TemporaryDirectory() as d:
        infile,outfile=Path(d)/'input',Path(d)/'states'
        y.astype('=f8').tofile(infile)
        p=subprocess.run([str(Path(exe).resolve()),str(L),str(N),str(T),infile,outfile,
                          str(tol),str(repair),str(refresh)],capture_output=True,text=True)
        if p.returncode:
            raise RuntimeError(f'L={L} N={N} {p.stderr} {p.stdout[-220:]}')
        vals=np.fromfile(outfile,dtype='=f8').reshape((N+2,L,22))
        stats=list(csv.DictReader(io.StringIO(p.stdout)))
        if not (len(stats)==N and np.array_equal(vals[1],y) and np.isfinite(vals).all()
                and all(float(s['residual'])<=float(s['tolerance']) for s in stats)):
            raise ValueError('invalid numerical output')
        return vals[0],vals[1:],stats


def rms(z):
    return float(np.sqrt(np.mean(z**2)))


def ten(z):
    return np.sqrt(np.sum(z*z,axis=1)+z[:,3]**2)


def obs(z):
    """Observation norm using Frobenius pairings and max across slots."""
    h=2*np.pi/len(z)
    p=np.roll(z,-1,0)
    m=np.roll(z,1,0)
    X=z[:,:7]
    slots = [ten(X),ten(z[:,11:18]),ten((p[:,:7]-m[:,:7])/(2*h)),
             ten(((p[:,:7]-X)+(m[:,:7]-X))/(2*h)),
             np.max(abs(z),axis=1),abs(m[:,7]),abs(m[:,18])]
    for side in [m,p]:
        slots += [np.max(abs(side[:,9:11]),axis=1),
                  np.max(abs((side[:,9:11]-z[:,9:11])/h),axis=1),
                  abs((side[:,8]-z[:,8])/h)]
    return rms(np.maximum.reduce(slots))


def write(path,rows):
    with open(path,'w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
