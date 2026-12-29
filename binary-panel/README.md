# A four-period identification result outside two generalized logistic families

**Scope.** Consider the binary response model with a known link, a scalar common slope, an unrestricted real individual intercept, and independent conditionally Bernoulli outcomes given the observed design and intercept. Use the fixed, bounded covariate path $(0,0,1,1)$. The intercept can follow any Borel probability law. Two candidate parameterizations may use entirely different intercept laws.

For a fixed known $h>0$, define

$$
A_h(x)=x(1+hx),\quad B(x)=1+x,\quad D_h(x)=A_h(x)+B(x),\quad
F_h(u)=\frac{A_h(e^u)}{D_h(e^u)}.
$$

**Theorem.** The four-period path distribution identifies the slope for every such $h$. At $h=2$, neither the odds nor their reciprocal is a finite sum of exponentials with nonnegative weights. At that same link, the prefix $(0,0,1)$ fails to identify the slope in general.

The distinction between three and four periods holds along this specific covariate sequence. A general classification would also have to address other supports and other links. The theorem does not require that $h$ be estimated. It assumes its value is known.

## Separating two candidate slopes

Write $r=\exp(\beta)$ and $x=\exp(\alpha)$. At the two covariate levels the success probabilities are $F_h(\alpha)$ and $F_h(\alpha+\beta)$. More generally, at any two positive arguments $x,y$ put

$$
b_i(x)=A_h(x)^i B(x)^{2-i},\qquad
P_{ij}(x,y)=\frac{b_i(x)b_j(y)}{D_h(x)^2D_h(y)^2},\qquad 0\le i,j\le2.
$$

Each entry is the probability of **one** ordered path with the given counts. Count probabilities would require binomial coefficients. Let $M_r(\mu)$ be the matrix obtained by integrating $P(x,rx)$ against the law $\mu$ of $\alpha$.

For a trial multiplier $s>0$, use the linear contrast $C_s(P)=\sum_{ij}c_{ij}P_{ij}$ with rows and columns starting at zero,

$$
c=\begin{pmatrix}
0 & s-s^2 & h-s\\
s^3-s^2 & -2hs^2-s^3+4s^2-s & s-s^2\\
hs^4-s^3 & s^3-s^2 & 0
\end{pmatrix}.
$$

One way to find it is to eliminate $x$ between the two odds equations. For odds $u$ at the first level, $x$ solves $hx^2+(1-u)x-u=0$. At the proposed second level, odds $v$ would give $hs^2x^2+(1-v)sx-v=0$. Subtract $s^2$ times the first equation from the second and eliminate the remaining linear term. The resulting polynomial in $u,v$ has degree at most two in each variable. Expansion yields the matrix above. Identification follows from the following signed factorization, which also rules out extraneous roots in the comparison used here.

$$
\begin{aligned}
D_h(x)^2 D_h(y)^2 C_s(P(x,y))
&=(sx-y)\,[hy(x+1)+s(hx+1)]\\
&\quad\cdot[hsyx+hy+hsx+1]\\
&\quad\cdot[(s-1)(1+hyx)+h(sx-y)+(sy-x)] .
\end{aligned}
$$

It is zero at $y=sx$. When $y<sx$ and $x\le sy$, necessarily $s>1$ and every bracket is strictly positive. These comparisons hold at every intercept. The probabilities are bounded, so integrating preserves equality at the trial multiplier and strict positivity in the separated model.

Suppose $0<r<s$.

* If $sr\ge1$, evaluate $C_s$. It is positive under $M_r(\mu)$ and zero under $M_s(\nu)$.
* If $sr\le1$, transpose both matrices and evaluate $C_{1/r}$. The transposed $s$ model uses $(sx,x)$, with $x<(1/r)sx$ and $sx\le(1/r)x$. Its contrast is positive. The transposed $r$ model has contrast zero.

The matrices cannot coincide. Injectivity of the exponential gives slope identification.

## Why this link is outside the two families

The odds as a function of $x=e^u$ are $G(x)=x(1+2x)/(1+x)$. Cauchy–Schwarz gives $f(a+b)^2\le f(2a) f(2b)$ for every finite sum $f$ of exponentials with nonnegative weights. For $f(u)=G(e^u)$ take $a=0,b=\log 2$. For $f(u)=1/G(e^u)$ take $a=\log(1/2),b=0$. Both violate the inequality. This excludes even arbitrary real exponents.

## A three-period counterexample

Retain the link $h=2$. In each model divide the weights by $41884458639278451$ and put the intercept at the log of the listed atom.

| Multiplier | Atom | Integer weight |
|---|---:|---:|
| $7/23$ | $1/8$ | 15051579552705696 |
| $7/23$ | $1/5$ | 21139589192308860 |
| $7/23$ | $6$ | 5693289894263895 |
| $4/13$ | $1/8$ | 28369928795511842 |
| $4/13$ | $1/5$ | 1422912208477274 |
| $4/13$ | $1/2$ | 7559342233948505 |
| $4/13$ | $10$ | 4532275401340830 |

The two different slopes are the logs of the multipliers. For the prefix design $(0,0,1)$ all eight ordered path probabilities coincide exactly. Conditional exchangeability of the first pair reduces the eight comparisons to six. The attached Python check also enumerates all eight directly.

## Connection to the literature

[Chamberlain (2010)](https://doi.org/10.3982/ECTA8419) studies the two-period case under specific design assumptions. [Davezies, D’Haultfœuille and Mugnier (2023)](https://doi.org/10.3982/QE1991) study a broader family for longer panels. Their conclusion asks whether other distributions allow point identification. This construction gives an affirmative example for a repeated two-level design under a known link. It leaves open a characterization over other designs, the unknown-link case and general efficiency questions.

See the [Lean separation argument](../Econometrics/Binary.lean), [link properties and observed-law theorem](../Econometrics/Link.lean) and [three-period witness](../Econometrics/Three.lean). The Lean files start from probability formulas for conditional independence. They do not formalize the derivation from an underlying structural shock process.
