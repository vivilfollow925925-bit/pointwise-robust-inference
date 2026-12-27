# How short can an honest confidence set be at a given observation law?

**Research preprint · 27 December 2026** · [Paper](paper/pointwise.pdf) · [中文说明](README.zh.md) · [Lean verification](verification.json)

All 1,024 observations agree. Could an honest confidence interval for the mean still have substantial length? The answer depends on how the data could have been altered.

Assume the clean variance is at most one and each index is independently marked with probability 1/64. After seeing the clean data and marks, an adversary may replace every marked observation and at most $k$ other observations. The marks are hidden. At 95% coverage, the exact pointwise optimum for the 95th percentile of the diameter at one preassigned constant input is as follows.

| Extra targeted replacements | Deterministic | Private randomization |
|---:|---:|---:|
| 0 | 0.10911364 | 0.09457187 |
| 3 | 0.17588214 | 0.16220232 |
| 16 | 0.31369538 | 0.30038821 |

Numbers are rounded. Coverage must hold over the entire model. The width criterion is evaluated under one specified observation law. A randomized procedure can report the whole line with positive probability. Its expected diameter can be infinite.

## Results

- [Fixed-law limit](paper/general.tex) and [simulation at a hard budget](paper/coupling.tex). The limiting width is the diameter of the set of compatible means. One procedure is honest at every sample size and attains the limit almost surely at each fixed observation law. It permits a compact family of unknown moment and corruption labels. For a variance bound, after sorting, the two empirical endpoints take linear time per label.
- [One preassigned constant sample](paper/atom.tex). A two-point moment extremizer gives a binomial inversion for every fixed order between one (excluded) and two (included), subject to the sample threshold in the paper.
- [One rule at all centers](paper/allcenters.tex) and [the optimal random shift](paper/both.tex). Exact formulas account for the possibility of a different constant sample under the same clean law. Requiring a single rule at every center has a strictly positive, exponentially small cost for a positive scale bound. The [gap](paper/universal.tex) and [expansions](paper/second.tex) quantify the difference.

For the general reference-law limit we prove the marked and independent-mixture results for failure probability at most 1/8. For pure targeted replacement that part is proved below about 0.08249, with the exact condition in Theorem 1. The constant-sample theorems allow up to 1/8 in all three models.

## Reproduce the checks

Use Python 3.10 or newer with assertions enabled. All numerical scripts use only the standard library. For the proof checker use Lean 4.11.0 and a built [mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/20c73142afa995ac9c8fb80a9bb585a55ca38308). Run from the repository root.

```sh
python check.py --lean /path/to/lean --mathlib /path/to/mathlib4
python experiments/verify.py
python experiments/centers.py
python experiments/shift.py
```

The projection and count script includes pointwise results and padded bounds from a conservative variant. The centers script uses integer signs to isolate 16 roots and resolve eight strict gaps. The shift script tests finite grids and asymptotic terms in floating point.

[Pointwise.lean](lean/Pointwise.lean) has 21 declaration checks. It verifies parts of the all-center proof including interval miss probabilities, a transfer of the supporting-line inequality, probability budget calculations and a lower bound given the weighted two-law coverage constraints. The distributional projection, count coupling, analytic root arguments and expansions are proved in the text. See the [scope](paper/checks.tex).

With Lake use `lake update`, `lake exe cache get` and `lake env python check.py`. In [paper](paper/), run `pdflatex main.tex` until cross-references stabilize.

The paper is open for review. These checks do not establish priority or external peer review.

[Research index](https://github.com/vivilfollow925925-bit/eureka-research) · [Related preprint on worst-case guarantees by label](https://github.com/vivilfollow925925-bit/adaptive-contamination-inference/releases/tag/v1.0.1)
