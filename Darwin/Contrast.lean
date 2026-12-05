import Darwin.Blending
import Darwin.Particulate

/-
The heredity premise, stated only as what is proved.

Under blending, one deviation from the mean is halved at every crossing with an
average mate, so it tends to 0, and so does an advantage proportional to it.
No positive lower bound holds at every generation.

Under haploid particulate selection with relative fitness `1 + s` (`s > 0`),
an allele frequency in `(0, 1)` tends to 1, and the change from the initial
frequency is eventually bounded away from 0. Under neutrality (`s = 0`) the
frequency is unchanged.
-/

namespace Darwin

theorem blending_swamped_particulate_fixed
    (d s p : Rat) (hs : 0 < s) (hp : 0 < p) (hp1 : p < 1) :
    TendsTo (blendDeviation d) 0
      ∧ (∀ c : Rat, TendsTo (fun n => blendingAdvantage c d n) 0)
      ∧ (¬ ∃ δ : Rat, 0 < δ ∧ ∀ n : Nat, δ ≤ (blendDeviation d n).abs)
      ∧ TendsTo (haploidIter s p) 1
      ∧ (∃ δ : Rat, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ haploidIter s p n - p)
      ∧ (∀ n : Nat, haploidIter 0 p n = p) :=
  ⟨blendDeviation_tendsTo_zero d,
    fun c => blendingAdvantage_tendsTo_zero c d,
    blending_no_persistent_gap d,
    haploidIter_tendsTo_one s p hs hp hp1,
    haploidIter_change_bounded_away s p hs hp hp1,
    haploidIter_neutral p⟩

end Darwin
