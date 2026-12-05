# Blending inheritance swamps a variant; particulate selection does not

In these models, a deviation that is averaged with the population mean every generation is halved each time and tends to zero, while under haploid selection at one locus a favoured allele's frequency strictly increases and tends to one.

Lean checks those steps in the models as defined here; it does not show that the models describe real organisms, and the definitions — one locus, constant fitness, an infinite population, and blending as the parental average — are premises, not data.

## Darwin's error

In *On the Origin of Species* (1859), chapter IV, Darwin argued that heritable variation, together with the fact that more individuals are born than can survive, causes favourable variation to accumulate. He assumed blending inheritance: an offspring's trait is a mixture of its parents'. That assumption is wrong for Mendelian heredity, and it is the assumption Fleeming Jenkin turned against the argument in the *North British Review* (1867). Under blending, a rare favourable variant is halved at each crossing with an ordinary mate, so the advantage is swamped. The proofs below make that heredity premise explicit. Names and dates only: nothing here is offered as a quotation.

## What is formalized

Everything is over the rational numbers, which are in Lean's standard library. Mathlib is not used. There is no `sorry` and no extra `axiom`.

**Blending.** `blendDeviation d n` is the deviation from the mean of a descendant that mates with an average individual for `n` generations. Each step halves it, so the value is `d / 2^n`, which tends to 0. An advantage proportional to the current deviation tends to 0 as well, and no positive gap persists at every generation.

**Particulate selection.** One haploid locus, two alleles, infinite population, constant relative fitness `1 + s` against `1`. The recursion is `p' = p (1 + s) / (1 + s p)`. For `s > 0` and `p` strictly between 0 and 1, `p'` is strictly larger than `p` and still strictly between 0 and 1; the iterates are strictly increasing and tend to 1; the change from the starting frequency is eventually bounded away from zero. If `s = 0`, the frequency is unchanged, so variation is kept. Diploid selection is not formalized.

**The tie.** `blending_swamped_particulate_fixed` is only the conjunction of those facts. It does not put both mechanisms in one dynamical system.

**Variance, with no new variation.** If the next generation is every ordered pair of parents from a finite list, offspring trait the parental average, the mean is unchanged and the population variance is halved. After `n` such rounds the variance is the original variance over `2^n`, so it tends to 0.

## Axioms

Every main theorem depends on `propext`, `Classical.choice`, and `Quot.sound`. Those are the kernel axioms already used to build Lean's integers and rationals; a rational carries a proof that the fraction is in lowest terms, and that proof is what brings the three axioms in. They are not assumptions about organisms or selection. The list is in [AXIOMS.md](AXIOMS.md), produced by `scripts/print-axioms.sh`.

## Build

The toolchain is pinned in `lean-toolchain` (Lean 4.36.0).

```sh
lake build
```

Continuous integration runs that command.

## Main theorems

| Theorem | What it says |
| --- | --- |
| `blendDeviation_step` | Each crossing with the mean halves the deviation. |
| `blendDeviation_eq` | After `n` crossings the deviation is `d / 2^n`. |
| `blendDeviation_tendsTo_zero` | That deviation tends to 0. |
| `blendingAdvantage_eq` | That advantage equals the deviation of the scaled initial value `c d`. |
| `blendingAdvantage_tendsTo_zero` | An advantage proportional to the deviation tends to 0. |
| `blending_no_persistent_gap` | No positive lower bound holds for every generation. |
| `variance_eq_raw` | Variance equals the mean of squares minus the square of the mean. |
| `mean_pairAverages` | Random blending preserves the mean. |
| `variance_pairAverages` | Random blending halves the variance. |
| `variance_blendGenerations` | After `n` rounds the variance is `v / 2^n`. |
| `variance_blendGenerations_tendsTo_zero` | With no new variation, variance tends to 0. |
| `haploidStep_increment` | `p' - p = s p (1 - p) / (1 + s p)`. |
| `haploidStep_one_sub` | `1 - p' = (1 - p) / (1 + s p)`. |
| `haploidStep_gt` | For `s > 0` and `p` in `(0, 1)`, `p' > p`. |
| `haploidStep_mem_open` | `p'` stays in `(0, 1)`. |
| `haploidStep_neutral` | If `s = 0`, then `p' = p`. |
| `haploidIter_neutral` | Neutrality leaves every iterate equal to `p`. |
| `haploidIter_bounds` | Every iterate stays in `(0, 1)` and is at least `p`. |
| `haploidIter_strict_step` | The iterates are strictly increasing. |
| `haploidIter_gap_le` | The distance to 1 shrinks at least geometrically. |
| `haploidIter_tendsTo_one` | The frequency tends to 1. |
| `haploidIter_change_bounded_away` | `p_n - p` is eventually at least some positive rational. |
| `blending_swamped_particulate_fixed` | The conjunction of the swamping facts and the fixation facts. |

## What was not proved

Diploid selection, drift, mutation, and any claim that these models describe real populations. Also not proved: a single recursion in which selection and blending act together. The comparison is between the two models.
