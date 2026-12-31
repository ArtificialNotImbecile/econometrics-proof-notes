# Which binary panels identify a slope in three periods?

[Read the 10-page research note](paper.pdf) · [中文说明](README.zh.md) · [Main Lean theorem](Econometrics/Classification.lean) · [Exact example](check.py)

For a known link with exponential odds tails, the full law of three binary outcomes identifies the scalar slope only in the two cases below. **Every triple of distinct covariates works for the nonlogistic family, even with irregular spacing.**

## Experiment and theorem

Fix a single real path $X$. Given a real intercept $a$, responses are independent with success probabilities $F(a+bX_i)$. The continuous, strictly increasing link $F$ has limits 0 and 1. Identification means that equality of the complete path laws for two real slopes and two arbitrary Borel probability laws of the intercept implies equality of slopes. The intercept distributions may differ.

Write $G=F/(1-F)$. Assume $G(z)\sim A e^{pz}$ at $-\infty$ and $G(z)\sim H e^{qz}$ at $+\infty$, with all four constants positive. Define

$$
R_{p,q}(u)=\frac{e^{qu}-1}{1-e^{-pu}},\qquad R_{p,q}(0)=q/p.
$$

| Known odds | Which three-period paths identify? | Least number of dates over all paths |
| --- | --- | --- |
| $C e^{kz}$ for $C,k>0$ | At least two different covariate values | 2 |
| $C R_{p,q}(z-t)$ for $C>0$, $t\in\mathbb R$, $p\ne q$ | Three different covariate values | 3 |
| All other odds satisfying the two equivalents | None | At least 4, possibly infinite |

For unequal rates, the second row can be checked with $t=\log(A/H)/(q-p)$ and $C=A e^{pt}$. The identity must hold for all $z$. For equal rates, only logit identifies in three periods. There is no differentiability assumption on the input link.

The example $p=1$, $q=\sqrt{2}$ lies outside both finite exponential families for odds and reflected odds. The proof supplies an explicit contrast on the six mixed paths. After orienting the design for a nonnegative slope, the magnitude of the true slope equals the **greatest zero** of this population contrast. Zero itself is always a root. See [Section 10](paper.pdf#page=10) for numbers and [Inversion.lean](Econometrics/Inversion.lean) for the theorem.

## Finite exponential sums

For $G(z)=\sum_{j=1}^m a_j e^{r_jz}$ with $0<r_1<\cdots<r_m$, $m\ge 2$ and all coefficients nonzero, three periods suffice exactly when

$$
r_j=j r_1,\qquad a_j=a_1(a_2/a_1)^{j-1}>0\quad (1\le j\le m).
$$

The hypothesis permits signed interior coefficients whenever the odds define a valid link. For instance, $e^z+e^{2z}+e^{3z}$ works with $(0,1,4)$, but changing the middle coefficient to 2 rules out **every** triple. Outside this progression we obtain $4\le T_{\min}\le 2m$. For two terms this gives the exact answer. For more terms the bounds can differ.

## Read the formal statements

This directory is a self-contained Lake project. Its definitions live in the namespace `Identification`. The proof map below is ordered by what each statement says.

| Statement | File and declaration |
| --- | --- |
| Conditional and integrated path laws, quantifiers, minimum | [BinaryDesign](Econometrics/BinaryDesign.lean) and [Certificate](Econometrics/Certificate.lean) |
| Tail hypothesis, shape and continuous extension | [TailData](Econometrics/TailData.lean), [TailScore](Econometrics/TailScore.lean), [Ratio](Econometrics/Ratio.lean) |
| Fixed-design and minimum-period equivalences | [Classification](Econometrics/Classification.lean) — `Tail.three_period_iff`, `Tail.minimum_three_iff`, `Tail.no_short_design` |
| Every positive pair of distinct real rates is realized | [Examples](Econometrics/Examples.lean) — `Tail.sharp_family` |
| Exact inversion from observed probabilities | [Inversion](Econometrics/Inversion.lean) — `Tail.Shape.greatest_zero` |
| Sorted signed sums, with $m=n+1$ | [FiniteClassification](Econometrics/FiniteClassification.lean) — `Tail.FiniteOdds.signed_three`, `signed_minimum` |
| Two-date characterization, two-mode length and general upper bound | [Two](Econometrics/Two.lean), [DuoSharp](Econometrics/DuoSharp.lean), [Single](Econometrics/Single.lean) |

For the necessity argument start with [SeparationTest](Econometrics/SeparationTest.lean). The limiting normal yields both an identity and derivative signs. [Scale](Econometrics/Scale.lean) and [Bridge](Econometrics/Bridge.lean) use these at large slopes. [Classify](Econometrics/Classify.lean) handles unequal rates, [Equal](Econometrics/Equal.lean) handles equal rates and [TailMain](Econometrics/TailMain.lean) reflects the outcome. Sufficiency uses [Chords](Econometrics/Chords.lean) and [AllSites](Econometrics/AllSites.lean).

## Reproduce

From this directory, with Git, Python 3 and Lean 4.8.0 available via elan, run

~~~sh
lake exe cache get
lake build
lake env lean MainChecks.lean
python3 audit.py
python3 check.py
~~~

[MainChecks.lean](MainChecks.lean) displays the eight main types and their dependencies. The manifest pins mathlib. The audit regenerates the declaration list in memory and compares it with [Audit.lean](Audit.lean). It asks Lean for the axioms of every listed theorem and fails on missing theorems or dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The exact arithmetic script exercises the contrast and outcome reflection for 2,400 laws. These examples are separate from the proof.

The typeset note builds with two runs of `pdflatex paper.tex`. Its [source](paper.tex) includes the references. [Verification details](VERIFICATION.md) give the results for this revision.

## Scope and status

The working paper by [Davezies, D’Haultfœuille and Mugnier](https://arxiv.org/abs/2009.08108) asks which distributions can permit point identification beyond their generalized logistic families. Compare [the published article](https://doi.org/10.3982/QE1991) and [Chamberlain (2010)](https://doi.org/10.3982/ECTA8419). This note makes the link known, keeps one fixed scalar path, and compares entire path laws. It leaves unknown links, general covariate support, estimation and efficiency open. The manuscript and formalization were developed with AI assistance. Neither peer review nor priority is claimed.
