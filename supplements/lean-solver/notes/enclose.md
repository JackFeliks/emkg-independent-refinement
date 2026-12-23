# How to read an interval record

Each step tests a box around a numerical proposal for the **discrete** implicit midpoint equation. In the example with eight sites, the state has 176 real coordinates. For the input and output centres $a,c$, let $E$ be the incoming half-widths and $R$ the trial output half-widths. All these widths are componentwise. The binary64 centres go into the optional trajectory file. The step records in the JSON Lines stream carry the bounds.

## What must be bounded

Write $m=(a+c)/2$, let $k$ be the exact rational time step and let $f$ denote the intended real vector field. The argument needs, in each coordinate $i$,

$$
E_i + |c_i-a_i-k f_i(m)| \le b_i,
\qquad
\tfrac12 |k D f_i(z)w| \le t_i.
$$

The second inequality needs differentiability and a bound for **every** midpoint $z$ of an input and a trial output and every direction with $|w_j|\le E_j+R_j$. A derivative at the centre alone does not suffice.

For a fixed input $x$ with $|x-a|\le E$, the map $y\mapsto x+k f((x+y)/2)$ then sends the trial box into the box of half-widths $b+t$ about $c$. If $b_i+t_i<R_i$ in every coordinate, the weighted sup norm with weights $R_i$ gives a contraction bound $\max_i t_i/R_i<1$. This gives one solution for that fixed input in the trial box. Other roots outside it are not excluded. The next step inherits $b+t$. The [step and chain theorems](../proofs/Tube.lean) require certificates for the steps and the stated matching of widths for the chain.

## What the program checks

[Enclose.propagate](../EMKG/Enclose.lean) uses integer endpoints in units of $2^{-128}$. The reported arrays `base`, `tangent`, `image` and `radii` represent $b,t,b+t,R$ in those units. The predicate `Tube.passes` checks matching nonempty lengths, arithmetic equality, strict inclusion and a separate comparison between `jump_sq` and `budget_sq`. The two jump quantities are already squared and scaled. The additional jump comparison is not itself a proof of the underlying real jump estimate. A search that cannot establish the tests is inconclusive.

For trigonometric evaluations the code bounds $\pi$ using the arctangent series at $1/5$ and $1/239$. It reduces the angle by whole turns and checks an absolute bound of 4. For the degree-64 Taylor expansions of sine and cosine the remainder on that range is at most $4^{65}/65!<2^{-128}$. The sine term of degree 64 vanishes. The implementation widens by one unit on each side for this remainder in addition to interval rounding. This describes the estimate the code is intended to implement. It does not certify every operation in that implementation.

## Where the proof stops

[Tube.certificate](../proofs/TubeBridge.lean) accepts the shape condition and the residual, differentiability and derivative bounds above as hypotheses. It uses inequalities extracted from a passing report. It does not prove that the program supplies those hypotheses for the real Hamiltonian. This requires checking the field graph and its differentiation, interval operations and transcendental functions, array indexing, the input enclosure and every step of the validation loop. The numerical evaluator and interval evaluator share the same field graph, so agreement alone cannot establish that the graph encodes the intended equations. A passing example also leaves the discretization error with respect to the continuous system open.
