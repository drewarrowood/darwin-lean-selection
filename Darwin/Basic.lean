/-
Order, division, and convergence lemmas for `Rat` used by the blending and
particulate models. No Mathlib: Lean's standard library already has `Rat`.
-/

namespace Darwin

/-- `a < c` from `a ≤ b` and `b < c`. -/
theorem lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  refine Rat.lt_of_le_of_ne (Rat.le_trans hab (Rat.le_of_lt hbc)) ?_
  intro heq
  rw [heq] at hab
  exact (Rat.not_le.mpr hbc) hab

/-- `a < c` from `a < b` and `b ≤ c`. -/
theorem lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  refine Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt hab) hbc) ?_
  intro heq
  rw [← heq] at hbc
  exact (Rat.not_le.mpr hab) hbc

theorem lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_lt_of_le hab (Rat.le_of_lt hbc)

theorem sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

theorem div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem inv_one : (1 : Rat)⁻¹ = 1 := by
  have h : (1 : Rat) ≠ 0 := by decide
  have hmul : (1 : Rat) * (1 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 1 h
  rwa [Rat.one_mul] at hmul

theorem div_div (a b c : Rat) : (a / b) / c = a / (b * c) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.mul_assoc, Rat.mul_comm b⁻¹]

theorem inv_lt_inv_of_lt {a b : Rat} (ha : 0 < a) (hab : a < b) : b⁻¹ < a⁻¹ := by
  have hb : 0 < b := lt_trans ha hab
  have h1 : a⁻¹ * a < a⁻¹ * b :=
    Rat.mul_lt_mul_of_pos_left hab (Rat.inv_pos.mpr ha)
  rw [Rat.inv_mul_cancel a (Rat.ne_of_gt ha)] at h1
  have h2 : 1 * b⁻¹ < a⁻¹ * b * b⁻¹ :=
    Rat.mul_lt_mul_of_pos_right h1 (Rat.inv_pos.mpr hb)
  rw [Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel b (Rat.ne_of_gt hb), Rat.mul_one] at h2
  exact h2

theorem inv_le_inv_of_le {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  by_cases heq : a = b
  · subst heq
    exact Rat.le_refl
  · exact Rat.le_of_lt (inv_lt_inv_of_lt ha (Rat.lt_of_le_of_ne hab heq))

theorem div_le_div_of_le_of_pos {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  have hmul := Rat.mul_le_mul_of_nonneg_right hab (Rat.le_of_lt (Rat.inv_pos.mpr hc))
  rwa [Rat.div_def, Rat.div_def]

/-- If the numerator is nonnegative and the positive denominator grows, the quotient shrinks. -/
theorem div_le_div_right_of_le {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hinv : c⁻¹ ≤ b⁻¹ := inv_le_inv_of_le hb hbc
  have hmul : a * c⁻¹ ≤ a * b⁻¹ := Rat.mul_le_mul_of_nonneg_left hinv ha
  rwa [Rat.div_def, Rat.div_def]

/-- Strict form: a positive numerator and a strictly larger positive denominator. -/
theorem div_lt_div_right_of_lt {a b c : Rat} (ha : 0 < a) (hb : 0 < b) (hbc : b < c) :
    a / c < a / b := by
  have hinv : c⁻¹ < b⁻¹ := inv_lt_inv_of_lt hb hbc
  have hmul : a * c⁻¹ < a * b⁻¹ := Rat.mul_lt_mul_of_pos_left hinv ha
  rwa [Rat.div_def, Rat.div_def]

theorem natCast_ne_zero_of_pos {n : Nat} (h : 0 < n) : (n : Rat) ≠ 0 := by
  intro hz
  exact Nat.ne_of_gt h (Rat.natCast_eq_zero_iff.mp hz)

/-- Archimedean property of `Rat`: every rational is strictly below some natural number. -/
theorem exists_nat_gt (q : Rat) : ∃ n : Nat, q < (n : Rat) := by
  have hlt : q < ((q.floor + 1 : Int) : Rat) := Rat.lt_floor_add_one q
  by_cases hpos : 0 < q.floor + 1
  · refine ⟨(q.floor + 1).toNat, ?_⟩
    have hnn : 0 ≤ q.floor + 1 := Int.le_of_lt hpos
    rw [← Rat.intCast_natCast, Int.toNat_of_nonneg hnn]
    exact hlt
  · refine ⟨1, ?_⟩
    have hle : q.floor + 1 ≤ 0 := Int.not_lt.mp hpos
    have hrat : ((q.floor + 1 : Int) : Rat) ≤ 0 := Rat.intCast_le_intCast.mpr hle
    have hq : q < 0 := lt_of_lt_of_le hlt hrat
    exact lt_trans hq (by decide : (0 : Rat) < 1)

theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (Nat.succ_pos 1)
    have hstep : 2 ^ n + 1 ≤ 2 ^ n + 2 ^ n := Nat.add_le_add_left hpow (2 ^ n)
    have hdouble : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by
      rw [← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.le_trans (Nat.succ_le_succ ih) (hdouble ▸ hstep)

theorem nat_le_two_pow_rat (n : Nat) : (n : Rat) ≤ (2 : Rat) ^ n := by
  have h : (n : Rat) ≤ ((2 ^ n : Nat) : Rat) := Rat.natCast_le_natCast.mpr (nat_le_two_pow n)
  simpa [Rat.natCast_pow] using h

theorem abs_div_of_pos {a b : Rat} (hb : 0 < b) : (a / b).abs = a.abs / b := by
  by_cases ha : 0 ≤ a
  · rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonneg (div_nonneg ha hb)]
  · have ha0 : a ≤ 0 := Rat.le_of_lt (Rat.not_le.mp ha)
    have hdiv : a / b < 0 := by
      have : a < 0 * b := by simpa [Rat.zero_mul] using Rat.not_le.mp ha
      exact (Rat.div_lt_iff hb).mpr this
    rw [Rat.abs_of_nonpos ha0, Rat.abs_of_nonpos (Rat.le_of_lt hdiv)]
    rw [Rat.div_def, Rat.div_def]
    exact (Rat.neg_mul a b⁻¹).symm

theorem one_div_pos {k : Nat} (hk : 0 < k) : 0 < 1 / (k : Rat) := by
  have hk' : 0 < (k : Rat) := Rat.natCast_pos.mpr hk
  have : (0 : Rat) * (k : Rat) < 1 := by
    rw [Rat.zero_mul]
    exact (by decide : (0 : Rat) < 1)
  exact (Rat.lt_div_iff hk').mpr this

theorem one_add_div_pos {k : Nat} (hk : 0 < k) : 0 < 1 + 1 / (k : Rat) := by
  have h1 : (0 : Rat) < 1 := by decide
  have h := (Rat.add_lt_add_left (a := (0 : Rat)) (b := 1 / (k : Rat)) (c := 1)).mpr (one_div_pos hk)
  rw [Rat.add_zero] at h
  exact lt_trans h1 h

private theorem bernoulli_diff (a b : Rat) (_hb : b ≠ 0) :
    (1 + a / b) * (1 + 1 / b) - (1 + (a + 1) / b) = a / (b * b) := by
  grind

/-- Bernoulli's inequality at `x = 1/k`: `(1 + 1/k)^n ≥ 1 + n/k`. -/
theorem bernoulli_inv (k n : Nat) (hk : 0 < k) :
    1 + (n : Rat) / k ≤ (1 + 1 / (k : Rat)) ^ n := by
  induction n with
  | zero =>
    rw [Rat.pow_zero]
    have hz : ((0 : Nat) : Rat) = 0 := Rat.natCast_eq_zero_iff.mpr rfl
    rw [hz, Rat.div_def, Rat.zero_mul, Rat.add_zero]
    exact Rat.le_refl
  | succ n ih =>
    have hk0 : (k : Rat) ≠ 0 := natCast_ne_zero_of_pos hk
    have hdiff := bernoulli_diff ((n : Rat)) (k : Rat) hk0
    have hc : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
      simp [Rat.natCast_add]
    rw [hc]
    have hden : 0 < (k : Rat) * (k : Rat) :=
      Rat.mul_pos (Rat.natCast_pos.mpr hk) (Rat.natCast_pos.mpr hk)
    have hnn : 0 ≤ (n : Rat) / ((k : Rat) * k) :=
      div_nonneg (Rat.natCast_nonneg (a := n)) hden
    have hsub : 0 ≤ (1 + (n : Rat) / k) * (1 + 1 / (k : Rat)) - (1 + ((n : Rat) + 1) / k) := by
      rw [hdiff]
      exact hnn
    have hstep :
        1 + ((n : Rat) + 1) / k ≤ (1 + (n : Rat) / k) * (1 + 1 / (k : Rat)) :=
      (Rat.le_iff_sub_nonneg _ _).mpr hsub
    have hmul := Rat.mul_le_mul_of_nonneg_right ih (Rat.le_of_lt (one_add_div_pos hk))
    rw [← Rat.pow_succ] at hmul
    exact Rat.le_trans hstep hmul

theorem zero_pow_succ (n : Nat) : (0 : Rat) ^ (n + 1) = 0 := by
  rw [Rat.pow_succ, Rat.mul_zero]

theorem pow_lt_pow_succ {a b : Rat} (ha : 0 ≤ a) (hlt : a < b) (n : Nat) :
    a ^ (n + 1) < b ^ (n + 1) := by
  have hb : 0 < b := lt_of_le_of_lt ha hlt
  induction n with
  | zero => simpa [Rat.pow_one] using hlt
  | succ n ih =>
    rw [Rat.pow_succ a (n + 1)]
    rw [Rat.pow_succ b (n + 1)]
    by_cases hz : a = 0
    · subst hz
      rw [Rat.mul_zero]
      exact Rat.mul_pos (Rat.pow_pos hb) hb
    · have ha0 : 0 < a := Rat.lt_of_le_of_ne ha (Ne.symm hz)
      have h1 : a ^ (n + 1) * a < b ^ (n + 1) * a :=
        Rat.mul_lt_mul_of_pos_right ih ha0
      have h2 : b ^ (n + 1) * a < b ^ (n + 1) * b :=
        Rat.mul_lt_mul_of_pos_left hlt (Rat.pow_pos hb)
      exact lt_trans h1 h2

theorem pow_lt_pow_of_lt_left {a b : Rat} (ha : 0 ≤ a) (hlt : a < b) {n : Nat} (hn : n ≠ 0) :
    a ^ n < b ^ n := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n => exact pow_lt_pow_succ ha hlt n

/-- `seq` tends to `limit` when the distance eventually stays below every positive rational. -/
def TendsTo (seq : Nat → Rat) (limit : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → (seq n - limit).abs < ε

end Darwin
