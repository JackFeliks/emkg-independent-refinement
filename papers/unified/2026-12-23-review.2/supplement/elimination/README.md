# A second exact check of the diagonal root count

For the fixed input in `eq:diag-seed` and zero vector fields, the reduced
equations give **four, three and two** distinct admissible endpoints as
the step crosses the positive fold. The step range is $0<k\le 3/8$.
The table below gives the increment test for the four specified pairs.
Ranks refer to admissible endpoints in increasing order of $z$.

| Step $k$ | $L$ | Negative and positive zeros of $P$ | Positive zeros in order | Accepted ranks |
|---|---:|---|---|---|
| 1/100 | 128 | 3 and 11 | `LLaSSMMbbcM` | 2 |
| 1/10 | 8192 | 3 and 11 | `LLaSSMMbbcM` | 2 |
| 3/20 | 8192 | 1 and 11 | `LLaSSMMbbcM` | none |
| 3/8 | 128 | 1 and 9 | `LLaSSMMcM` | none |

## Replay

Run the following command here with Python 3.12. It uses only the
standard library. Keep assertions enabled.

~~~sh
python3 -E -s -S -B verify.py
~~~

Require exit status zero and the following final line.

~~~text
PASS sha256 0898e02e4ac37f40b83925cab5ae6a846ab8d50a8e7d088e138660c4a32482a5
~~~

The program constructs the polynomial from the equations, computes
the parameter tests and isolates all sample roots. Only then does it read
`certificate.json` and compare every byte with the recomputed result.
In a separate copy without the JSON file, appending `--emit` creates a
fresh certificate and refuses to overwrite an existing one.
`SHA256SUMS` covers the files in this directory except itself.

## Signed elimination and reconstruction

In `eq:diag-AV`, write $b=1-X^2$, $D=2z-k$ and $T=z^2+4$.
Use a signed variable $X$ during elimination and impose $X>0$ on
reconstruction. The letters $q,r,s$ below are polynomial coefficients.

~~~text
F = aX^4 + cX^2 + e = 12 z^2 T A(1-X^2)
G = qX^2 + rX + s = 24 z^2 T^2 (V(1-X^2) - zX)

a = 3 z^2 T                 c = -(12Dz + 18z^2) T
e = (15z^2 + 8Dz - 3D^2) T - 48z^4
q = 9Dz T^2                 r = -24 z^3 T^2
s = (3D^2 - Dz) T^2 + 96 z^4 (z^2 - 2)
~~~

`derive.py` expands the six by six Sylvester determinant
$R=\operatorname{Res}_X(F,G)=144 z^4 T^2 P$. The primitive polynomial
has 90 terms, leading term $-200448z^{28}$ and constant term
$5308416k^8$ in $z$.

With $Y=X^2$ put $J=(qY+s)^2-r^2Y$ and $hY+i=aJ-q^2F$.
Here $J$ denotes an auxiliary polynomial. Direct expansion gives
$ai^2-cih+eh^2=aR$. Thus at a real zero of $P$ with $z\ne0$,
$h=0$ would force $i=0$. This is excluded by the resultant test on the
numerators of $H,I$ from `eq:diag-elim`, since
$(H,I)=(-h,h+i)/(a(24z^2T^2)^2)$. Consequently $Y=-i/h$ solves
$aY^2+cY+e=0$ and $J=0$. The unique $X=-(qY+s)/r$ satisfies $X^2=Y$
and $G=0$. These steps divide by neither $D$ nor $q$.

Retain $z>k/4$, $X>0$ and $X^2<2$. The equivalent sign test is
$V>0$ at positive $z$. In the table, `L` fails the lapse test, `M`
has $b<-1$ after passing that test, and `S` passes the domain tests
but has the wrong sign. The admissible classes `a`, `b`, `c` lie in
$(k/4,k/2)$, $(k/2,1)$, $(1,\infty)$ respectively.

### Independent coefficient comparison

Write $A=b^2/4+A_1b+A_0$ and $V=V_1b+V_0$.
Then $B-4V_1^2A=Hb+I$. The function `check_grid` recomputes this
remainder directly in rational arithmetic and checks

$$
P=82944 z^8 T^8 (I^2/4-A_1 I H+A_0 H^2).
$$

The products $zA_1,z^2TA_0,zV_1,z^2T^2V_0$ have bidegrees at most
$(1,1),(2,4),(1,1),(2,6)$ in $(k,z)$. Hence $z^3T^2H,z^4T^4I$
have bidegrees at most $(3,9),(4,14)$. Both sides of the displayed
identity are polynomials of bidegree at most $(8,28)$. Agreement on
$k=1,\ldots,9$ and $z=1,\ldots,29$ proves equality by interpolation
in each variable. These nodes test a polynomial identity only.

## Parameter intervals and local shape

`exact.py` forms Sturm chains by primitive pseudo-division. When the
remainder is multiplied by the leading coefficient to power $e$,
the next term uses the sign factor $-\operatorname{sign}(\mathrm{lc})^e$.
For bidegrees $(u,m),(v,n)$ the resultant in $z$ has $k$ degree at most
$un+vm$. Simultaneous reversal of $k,z$ fixes its parity, which permits
interpolation in $k^2$ after extracting a possible factor $k$.
Each specialization used in the interpolation preserves both $z$ degrees.

The parameter checks reproduce `tab:diag-delta`. The extra separator
$z=1/2$ is tested only through $k=1/100$. After removing the indicated
powers of $k$, no boundary polynomial vanishes on the tested interval.
For $0<k\le 3/8$ the discriminant has two distinct zeros. Its Sturm variations drop
from 58 to 57 to 56. One Descartes variation on each stated subinterval
establishes simplicity, including multiplicity.

`folds.py` encloses each solution of $P=P_z=0$ in a rational rectangle.
Opposite signs of $P_z$ on the two constant-$z$ faces and a strict
sign of $P_{zz}$ give a unique critical point on each vertical slice.
Its value varies strictly with $k$ because its derivative is $P_k$.
The signs on the constant-$k$ faces follow from Taylor's formula with
an interval bound on $P_{zz}$. They are opposite, so a unique fold
lies inside. The first is at negative $z$. At the second, the recovered
root has class `b` and

$$
0.344261<k_*<0.344263,\qquad
0.438245227080\le 2P_k/P_{zz}\le 0.438245227128.
$$

This ratio is the squared coefficient of $\sqrt{k_*-k}$ in the
expansion of $z$ in `thm:diag-count`. The manuscript gives the
continuation argument and the passage from isolated samples to the
entire parameter interval.

## Reading the evidence

- `P_k_z_c` lists triples of exponents of $k,z$ and integer coefficient.
  Each entry in `parameter` gives the removed exponent `m`, remaining
  primitive coefficients in ascending order, Sturm variations and
  Descartes count. The discriminant is represented up to constant scale.
- `folds` stores rational centers and half-widths. In `samples`, the
  interval `z` encloses one real zero. Every pair ending in `_e12`
  gives outward integer bounds divided by $10^{12}$. These compact
  bounds are for inspection. The tests use full rational intervals.
- `samples.py` checks all 14 entries of `tab:diag-jumps`.
  Here `floor_e6` is the floor of one million times the endpoint
  increment. Omitting the sign test adds two false candidates per
  sample. Using the midpoint increment falsely accepts rank 2 at
  $k=3/20$. The fields `no_sign_filter` and `wrong_half_pass` record
  these controls.
- `identities.py` checks the ten canonical derivatives, reconstruction,
  selected cancellations, the moving-input cubic identities and rational
  constants in the link estimate. The matrix reduction, anisotropy
  inequalities, link exclusion and local uniqueness arguments require
  the analytic proofs in the paper. The calculation concerns homogeneous
  data and gives no count of spatially varying solutions.
