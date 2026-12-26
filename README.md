# Littlewood's problem modulo a prime

Lean 4 proofs of **Theorem A.1 and Lemma A.2** from Appendix A of Xiyu Hu's [*Littlewood's Problem Modulo a Prime: Rank Rigidity, Inverse Theory, and Sharp Bounds*](https://hexagonmath.org/2612.01847). The main statements use only the usual foundations of mathlib. They need no additional mathematical hypotheses.

[Main theorems](Littlewood/Main.lean) · [Rank lemma](Littlewood/Rank.lean) · [Statement and axiom checks](Audit.lean) · [Verification record](Verification.txt)

## What is proved

Let $p$ be prime and $f$ an integer-valued function on $G=\mathbb Z/p\mathbb Z$. Put

$$
m=\min_{c\in\mathbb R} |\{x\in G:f(x)\ne c\}|,\qquad
\widehat f(r)=\frac1p\sum_{x\in G} f(x)\exp(-2\pi i xr/p).
$$

The formal theorem `Littlewood.theorem_A1_exp` states the estimate using the exponential sums directly.

$$
\sum_{r\ne0}|\widehat f(r)|\ \ge\ \frac{\log(1+m)}{70}.
$$

For $m\ge1$, `theorem_A1_sharp` proves the more precise bound

$$
\max\left\{\frac12,\frac{\log 5}{16\pi}\log(m/3)-\frac12\right\}
\le \sum_{r\ne0}|\widehat f(r)|.
$$

For a set $A\subset G$, `indicator_A1_exp` gives the full Fourier norm bound with $m=\min(|A|,p-|A|)$. This proves the logarithmic estimate of Theorem 1.1. The inverse theory, sharp extremal classification and other results in the main text are outside this project.

For rational-valued $f$, let $T_{xy}=f(x-y)$. If $R,C$ are independent uniform $k$-subsets of $G$, $1\le k\le p$, then `lemma_A2` proves

$$
\mathbb E\,\mathrm{rank}_{\mathbb Q}\,T[R,C]\ \ge\ \frac{k}{8}\min(1,km/p).
$$

The statement accepts any natural number $m$ bounded by the number of disagreements with every rational constant. This permits the minimum itself. [Audit.lean](Audit.lean) spells out the sample average using mathlib finite sets.

## Reproduce the checks

With Elan installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

The project pins Lean 4.32.1 and mathlib 4.32.1. The audit checks all project declarations, including private and generated declarations. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. The replay loads a separate mathlib environment, rechecks the logical declarations and compares their types. It can use more memory than the build.

## Proof map

| Step | Lean files | Main idea |
|---|---|---|
| Primality and small samples | [FourierRank](Littlewood/FourierRank.lean), [RankBase](Littlewood/RankBase.lean) | Nonconstant rational circulants have rank at least $p-1$. |
| Prediction | [Predict](Littlewood/Predict.lean) | Interpolation on sampled rows and columns identifies the mixed rank increment with a prediction error. |
| Sampling | [Sampling](Littlewood/Sampling.lean), [Translate](Littlewood/Translate.lean) | Average over both sample sizes, then translate both coordinates by one uniform group element. |
| Comparison | [Ensemble](Littlewood/Ensemble.lean), [Sparse](Littlewood/Sparse.lean), [Compare](Littlewood/Compare.lean), [TwoSamples](Littlewood/TwoSamples.lean) | Compare two independent forecasts on a matching and bound its size by rank and support. |
| Rank conclusion | [Const](Littlewood/Const.lean), [Numbers](Littlewood/Numbers.lean), [Rank](Littlewood/Rank.lean) | The constant and nonconstant cases both exclude a mean rank below the claimed threshold. |
| Determinants | [GramCore](Littlewood/GramCore.lean), [GramUpper](Littlewood/GramUpper.lean), [Gram](Littlewood/Gram.lean) | Expand principal Gram minors, sample one coordinate at a time, then apply Jensen's inequality. |
| Fourier norm | [Fourier](Littlewood/Fourier.lean), [IntegralKernel](Littlewood/IntegralKernel.lean), [IntegralSum](Littlewood/IntegralSum.lean), [Bridge](Littlewood/Bridge.lean) | Diagonalize the circulant, telescope a finite arctangent estimate, and remove the zero frequency. |

### Differences from the written argument

The proof only needs a uniform lower bound for the joint good event. Simultaneous translation preserves the difference of the two indices, so that event can have different probabilities on different diagonals. We average over a common shift and bound each bad marginal separately. We pool all sample sizes before selecting one prediction for each difference.

The support inequality uses deterministic induction. For a square minor with nonzero diagonal, delete a minimum-degree row's support from both index sets. The rank falls by at least one, and at least the square of that degree in nonzero entries is removed. This avoids choosing a triangular orientation in the random ordering argument.

The last step uses finite differences of an explicit primitive in place of an improper integral. The numerical constants in both versions of Theorem A.1 are retained.

## Attribution

The source manuscript is by Xiyu Hu. The Lean code, adaptations of the proof and documentation were generated with OpenAI Codex at Xiyu Hu's request. Kernel checking verifies the formal statements. It does not certify the rest of the manuscript or imply independent human review.
