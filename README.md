# A weighted second moment for Erdős problem 176

Every signing of the first $49152 k^2 \lfloor\sqrt k\rfloor$ integers has a length-$k$ arithmetic progression of positive step and absolute discrepancy at least $\sqrt k$. The threshold stays exact for nonsquare lengths. The estimate improves the exponent of [a published Lean source giving a cubic upper bound](https://github.com/alejandroperezvalseca/erdos-176/blob/70947c2e96b4250b9ef0294216f5df530a1fe716/formal/Erdos176/Bound.lean). The constant is large, so the earlier estimate is better at many finite lengths.

Read the [mathematical proof](PROOF.md) and [combined theorem](Progressions.lean). The [problem](https://www.erdosproblems.com/176) asks for good bounds and specifies three exponential questions. This project treats those questions together and supplies quantitative bounds. The general request has no prescribed rate. Optimality for all thresholds remains outside these results.

## Statements

[ForcesAbs](Progressions/RealForm.lean) uses the sum of $k$ signs starting at $a$ with step $d$, both positive integers, and $a+(k-1)d\le N$. The test is an absolute value greater than or equal to a real threshold. A signing extends outside the interval arbitrarily. [Basic](Progressions/Basic.lean) and [SquareRoot](Progressions/SquareRoot.lean) use squared integer thresholds for the positive bounds.

| Lean theorem in namespace `Progressions` | Content |
| --- | --- |
| [pair_identity](Progressions/Pair.lean), [moment_nonneg](Progressions/Moment.lean) | Each weighted cross term is a sum of squares with nonnegative coefficients. |
| [deficit_lower](Progressions/Lower.lean), [square_root](Progressions/SquareRoot.lean) | Counting adjacent progressions yields the exact square-root bound. |
| [quadratic](Progressions/Gap.lean), [bounds](Progressions/RealForm.lean) | For $T\le k$ and $k\le q(k+1-T)$ the threshold $\sqrt T$ needs at most $654qk^2$ points. |
| [general_bound, has_least](Progressions/General.lean) | Comparison with twice the van der Waerden number at the shorter length $\lceil(k+\ell)/2\rceil$ for $1\le\ell\le k$, and existence of the least forcing length. |
| [positive_answers](Progressions/RealForm.lean) | One integer base works for threshold two from length two and the square root from length one. |
| [proportional, answers](Progressions/Answers.lean) | The imported superexponential result rules out a fixed exponential at every positive proportion. |
| [erdos176](Progressions.lean) | Combined statement. |

## Authorship and review

The account jackanderson123456 directed the research and authorized submission. OpenAI Codex developed the weighted argument, wrote the exposition and Lean code, and ran the checks. The contribution offered for review is the quantitative exact-threshold improvement and the accompanying formal development. It makes no claim to the first answers to the exponential questions. No independent review, award or priority determination is implied.

* Earlier results include [Kitamura and related work](https://erdosproblems.ai/wiki/problems/discrepancy/E0176), [a Gram argument](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/erdos_0176/gram_carry_rank.md), [the subcritical quadratic bound](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy) and [Perez-Valseca's sharper results for threshold two and the common exponential base](https://github.com/alejandroperezvalseca/erdos-176). These sources are background. The proof through [RealForm](Progressions/RealForm.lean) depends only on Mathlib and this project's modules.
* The proportional theorem is due to [Cinna Davis](https://itsdavis.com/) with OpenAI Codex. See [the original work](https://itsdavis.com/solved-conjectures/results/erdos-176-proportional/) and [fixed source](https://github.com/1337isnot1337/solved-conjectures/blob/1126c1415e34680765428e289264f71c9441bffb/lean/Conjectures/Erdos176Proportional.lean). Its eleven modules are generated as an attributed dependency. See [notice](third_party/Davis/NOTICE), [MIT terms](third_party/Davis/LICENSE) and [pins](third_party/Davis/pins.json). The only compatibility changes rename three lemma references.
* [Ramsey](Progressions/Ramsey.lean) adapts the coordinate-sum argument from Mathlib's Hales–Jewett file to retain a finite interval bound.

## Reproduce

Start in a fresh checkout of the selected commit. Use Python 3.10 or newer, [Lean 4.33.0-rc1](lean-toolchain) and the nine pinned packages in [lake-manifest.json](lake-manifest.json), including Mathlib `da1f94df976c7cd38117281c57d6ee3046c8d104`. The optional cache command can be omitted to build dependencies locally.

```sh
python prepare.py
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
lake env leanchecker --fresh --verbose Audit
```

For offline preparation, replace the first command with `python prepare.py /path/to/solved-conjectures` using the pinned upstream tree with original line endings. The script checks both input and generated hashes. To build only the new estimates without the imported proportional dependency, use `lake build Progressions.General` after installing Mathlib. [Audit.lean](Audit.lean) lists the targets. The expected axiom set for each is `[propext, Classical.choice, Quot.sound]`.
