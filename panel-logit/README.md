# Dynamic multinomial logit

The [five-page note](proof.pdf) gives a candidate proof of [Conjecture 1, v2](https://arxiv.org/pdf/2610.17104v2#page=20). The fixed effects enter as positive weights. The argument separates fractions by their denominator hyperplanes and compares different insertion orders on subsets of times. The general-position condition appears on page 1 and is checked for two parameterizations with freely varying designs on page 5.

For $Q$ alternatives and $T$ observations after the initial condition the proposed dimension is

$$
Q^T-\sum_{b=0}^{\min(T-1,Q-1)}\binom{T-1}{b} Q^b (Q-b).
$$

At $Q=T=3$ this gives three independent moments. If the second and third transition weights are identical, swapping the first two indices yields proportional paths as functions of the fixed effects, giving at least nine independent moments. Such restrictions matter for empirical uses.

Run `python3 panel-logit/check.py` from the root. It compares 1,600 dimension counts and computes ranks directly modulo 1,000,003 for 13 model examples plus a degenerate control. The [captured results](verification.txt) are finite checks. The proposed general proof remains subject to review.

To rebuild the PDF run pdfLaTeX twice on proof.tex in this directory. The stated date is the date of the note. See [sources](../SOURCES.md) for the scope of the literature check.
