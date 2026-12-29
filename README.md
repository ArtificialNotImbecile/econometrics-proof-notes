# Econometrics proof notes

Research in progress on identification with short panels and unrestricted individual effects. This repository contains AI-assisted derivations, formal statements in Lean 4 and independent finite checks. The work has not been peer reviewed. No claim of publication priority is made.

## 1. A binary panel with a sharp three-versus-four comparison

For a known link outside two standard generalized logistic families, can the common slope be recovered even if the intercept distribution is completely unknown?

**Yes, for a particular bounded design.** With covariates $(0,0,1,1)$ the path distribution identifies the slope for the known link

$$
F_h(u) = \frac{e^u(1+h e^u)}{1+2e^u+h e^{2u}}, \qquad h>0.
$$

At $h=2$ neither the odds nor the inverse odds is a nonnegative finite sum of exponentials. On the prefix $(0,0,1)$ two different slopes produce exactly the same eight path probabilities. The theorem allows the models to use different distributions of the individual effect.

* [Proof, exact counterexample and scope](binary-panel/README.md)
* Lean checks [the separating contrast](Econometrics/Binary.lean), [identification from path probabilities and the link family](Econometrics/Link.lean) and [the three-period counterexample](Econometrics/Three.lean).
* The general classification across links and designs remains outside these results.

## 2. A proposed basis for dynamic multinomial logit

[Proof note (PDF)](panel-logit/proof.pdf) · [Source](panel-logit/proof.tex) · [Assumptions and checks](panel-logit/README.md)

The note addresses Conjecture 1 of [Dano, Honoré and Weidner, v2](https://arxiv.org/abs/2610.17104v2) under a stated general-position condition. It gives a dimension formula and an argument for the particular basis proposed in that paper. The full conjecture has **not** been checked end to end in Lean.

## Reproduce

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

第一题已用 Lean 检查四期识别、三期反例和一个超出已有分布族的例子。这里假定链接函数已知，允许任意个体固定效应分布。一般的分布分类和效率界问题仍然开放待查。第二题有手写证明草稿和精确计算，完整形式化尚未结束。

[Literature and scope](SOURCES.md) records the search boundaries. Cite a specific commit when discussing these working notes.
