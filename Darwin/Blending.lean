import Darwin.Basic

/-
Blending inheritance, as Darwin assumed and as Fleeming Jenkin used against him.

An offspring's trait is the average of its parents' traits. A variant whose
deviation from the population mean is `d`, crossed each generation with an
average mate (deviation 0), has offspring deviation `d / 2`.
-/

namespace Darwin

/-- Deviation from the population mean along a line of descent that mates with
the mean every generation. -/
def blendDeviation (d : Rat) : Nat → Rat
  | 0 => d
  | n + 1 => blendDeviation d n / 2

/-- Each crossing with the mean halves the deviation. -/
theorem blendDeviation_step (d : Rat) (n : Nat) :
    blendDeviation d (n + 1) = blendDeviation d n / 2 :=
  rfl

/-- After `n` such crossings the deviation is `d / 2^n`. -/
theorem blendDeviation_eq (d : Rat) (n : Nat) : blendDeviation d n = d / (2 : Rat) ^ n := by
  induction n with
  | zero =>
    unfold blendDeviation
    rw [Rat.pow_zero, Rat.div_def, inv_one, Rat.mul_one]
  | succ n ih =>
    rw [blendDeviation_step, ih, div_div, ← Rat.pow_succ]

/-- The deviation is swamped: it tends to 0, however large the finite initial `d`. -/
theorem blendDeviation_tendsTo_zero (d : Rat) : TendsTo (blendDeviation d) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (d.abs / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [blendDeviation_eq, sub_zero]
  have hpow : 0 < (2 : Rat) ^ n := Rat.pow_pos (by decide : (0 : Rat) < 2)
  rw [abs_div_of_pos hpow]
  have hNle : (N : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn
  have hbig : d.abs / ε < (2 : Rat) ^ n :=
    lt_of_lt_of_le (lt_of_lt_of_le hN hNle) (nat_le_two_pow_rat n)
  have hmul : d.abs < (2 : Rat) ^ n * ε := (Rat.div_lt_iff hε).mp hbig
  exact (Rat.div_lt_iff' hpow).mpr hmul

/-- Selective advantage at generation `n`, taken proportional to the current
deviation. `c` is the constant of proportionality. -/
def blendingAdvantage (c d : Rat) (n : Nat) : Rat :=
  c * blendDeviation d n

theorem blendingAdvantage_eq (c d : Rat) (n : Nat) :
    blendingAdvantage c d n = blendDeviation (c * d) n := by
  unfold blendingAdvantage
  rw [blendDeviation_eq, blendDeviation_eq]
  grind

/-- An advantage proportional to deviation is swamped along with the deviation. -/
theorem blendingAdvantage_tendsTo_zero (c d : Rat) :
    TendsTo (fun n => blendingAdvantage c d n) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := blendDeviation_tendsTo_zero (c * d) ε hε
  refine ⟨N, fun n hn => ?_⟩
  show (blendingAdvantage c d n - 0).abs < ε
  rw [blendingAdvantage_eq]
  exact hN n hn

/-- One initial variant does not keep a deviation bounded away from zero.
For every candidate gap `δ > 0` some generation falls below it. -/
theorem blending_no_persistent_gap (d : Rat) :
    ¬ ∃ δ : Rat, 0 < δ ∧ ∀ n : Nat, δ ≤ (blendDeviation d n).abs := by
  intro h
  rcases h with ⟨δ, hδ, hall⟩
  obtain ⟨N, hN⟩ := blendDeviation_tendsTo_zero d δ hδ
  have hlt := hN N (Nat.le_refl N)
  rw [sub_zero] at hlt
  exact (Rat.not_lt.mpr (hall N)) hlt

end Darwin
