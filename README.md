# Econometrics proof notes

Research in progress on identification with short panels and unrestricted individual effects. This repository contains AI-assisted derivations, formal statements in Lean 4 and independent finite checks. The work has not been peer reviewed. No claim of publication priority is made.

## Main result — Which binary panels identify a slope in three periods?

**[Research note (PDF)](three-period/paper.pdf) · [Theorem and reproduction](three-period/README.md) · [中文说明](three-period/README.zh.md) · [Lean](three-period/Econometrics/Classification.lean)**

Fix a known link, a single scalar covariate path and an unrestricted intercept distribution. Suppose the odds have leading equivalents $Ae^{pz}$ at the left end and $He^{qz}$ at the right, with positive constants. Three periods identify the slope globally exactly in the following cases.

* For ordinary logit the path must have at least two different values.
* Otherwise the three values must be distinct, $p\ne q$, and the odds must have the form
  $G(z)=C(e^{q(z-t)}-1)/(1-e^{-p(z-t)})$ for $C>0$, with $G(t)=Cq/p$.

Every positive pair of distinct real rates occurs, including irrational ratios. The paper gives a population inversion formula and an exact three-period test for finite exponential sums of any length. Outside the tail class and beyond three periods, general classification questions remain.

The new Lean project is self-contained. From the repository root, run

~~~sh
cd three-period
lake exe cache get
lake build
lake env lean MainChecks.lean
python3 audit.py
python3 check.py
~~~

## Earlier notes

### 1. A binary panel with a sharp three-versus-four comparison

For a known link outside two standard generalized logistic families, can the common slope be recovered even if the intercept distribution is completely unknown?

**Yes, for a particular bounded design.** With covariates $(0,0,1,1)$ the path distribution identifies the slope for the known link

$$
F_h(u) = \frac{e^u(1+h e^u)}{1+2e^u+h e^{2u}}, \qquad h>0.
$$

At $h=2$ neither the odds nor the inverse odds is a nonnegative finite sum of exponentials. On the prefix $(0,0,1)$ two different slopes produce exactly the same eight path probabilities. The theorem allows the models to use different distributions of the individual effect.

* [Proof, exact counterexample and scope](binary-panel/README.md)
* Lean checks [the separating contrast](Econometrics/Binary.lean), [identification from path probabilities and the link family](Econometrics/Link.lean) and [the three-period counterexample](Econometrics/Three.lean).
* The [new result](three-period/README.md) excludes all three-period paths for $h\ne 1$ since both tail rates are one and the odds are nonlogistic. Together these results give a minimum of four periods for that case.

### 2. A proposed basis for dynamic multinomial logit

[Proof note (PDF)](panel-logit/proof.pdf) · [Source](panel-logit/proof.tex) · [Assumptions and checks](panel-logit/README.md)

The note addresses Conjecture 1 of [Dano, Honoré and Weidner, v2](https://arxiv.org/abs/2610.17104v2) under a stated general-position condition. It gives a dimension formula and an argument for the particular basis proposed in that paper. The full conjecture has **not** been checked end to end in Lean.

### Reproduce the earlier notes

Use a working Lean installation with elan, Git and Python 3. The toolchain is Lean 4.8.0. The Lake manifest pins mathlib and its dependencies. Run the following from the repository root.

~~~sh
lake exe cache get
lake build
python3 audit.py
python3 binary-panel/check.py
# Optional, requires NumPy (tested with 2.2.6)
python3 panel-logit/check.py
~~~

[Audit.lean](Audit.lean) prints the logical dependencies of the listed theorems. The audit script rejects dependencies outside Lean's standard set of propositional extensionality, classical choice and quotient soundness. The Python examples test formulas on finite inputs. Check the precise Lean statements and model assumptions before using the conclusions.

## 研究范围

最新结果给出指数赔率尾部假设下的三期识别充要条件，并用 Lean 形式化验证。一般分布的完整分类、三期不够时更长面板的精确最少期数和效率界仍有待研究。[中文说明](three-period/README.zh.md)列出了假设和适用范围。早期动态多项 Logit 笔记尚未完成全部形式化。

[Literature and scope](SOURCES.md) records the search boundaries. Cite a specific commit when discussing these working notes.
