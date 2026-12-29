# Computing dynamically stable matchings by learning from blocking pairs

[Zenodo DOI](https://doi.org/10.5281/zenodo.25744790)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Doval, Theoretical Economics 17 (2022), §4, p. 703, Algorithms, unnumbered question](https://econtheory.org/ojs/index.php/te/article/viewFile/4187/33808/982#page=17). For every finite horizon, including T ≥ 3, compute a Definition 6 dynamically stable plan in the known-arrival irreversible marriage model. One stable continuation per trial, at most ab+1 trials per state; polynomial for fixed horizon. A separate signature algorithm recovers each agent’s worst stable plan. Existence was known; this is an algorithmic answer and an alternative existence proof, not a priority claim or a joint polynomial bound.

[Doval，Theoretical Economics 17 (2022) §4 第 703 页 Algorithms 无编号问句](https://econtheory.org/ojs/index.php/te/article/viewFile/4187/33808/982#page=17)。已知到达、不可逆一对一模型中，任意有限期（含 T≥3）计算定义 6 的动态稳定计划。每轮只需一个稳定续局，每状态至多 ab+1 轮，固定期数为多项式。另用联合签名求各自最坏稳定计划。存在性已知；本文为算法回答兼已知存在性的另一证明，不主张首创或联合多项式界。

## Verification

Lean 4.36.0 with pinned Mathlib, sh verify.sh, ten standard-axiom checks. Recursive stability, exit-only certification, strict growth and bounded local repair given stable children, and horizon induction under a static solver specification. Static DA instantiation, economic interpretation, global cost and exact worst-plan compression are on paper. Exact Python regression: 161 small markets and 2405 individual minimum checks.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Laura Doval · Dynamically stable matching · Theoretical Economics 17 (2022), 687–724 · §4 p.703](https://econtheory.org/ojs/index.php/te/article/viewFile/4187/33808/982#page=17)
- [Journal article · Definitions 5–7, equation (1), Theorem 1, Appendix A.1](https://doi.org/10.3982/TE4187)
- [Doval · Dynamic Matching · author chapter, June 2025, p.42](https://static1.squarespace.com/static/63aa4edf709f275ab6a8f017/t/6850fe2bb93cc745c35a8b1c/1750138412234/chapter-05.31.25.pdf#page=42)
- [Doval and Schenone · Consistent conjectures in dynamic matching markets · Mathematical Social Sciences 132 (2024), 114–127](https://doi.org/10.1016/j.mathsocsci.2024.11.002)
- [Gale and Shapley · College admissions and the stability of marriage · American Mathematical Monthly 69 (1962), 9–15](https://doi.org/10.1080/00029890.1962.11989827)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
