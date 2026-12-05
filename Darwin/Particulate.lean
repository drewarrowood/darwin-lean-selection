import Darwin.Basic

/-
Particulate (Mendelian) inheritance at one haploid locus.

Two alleles. The favoured allele has relative fitness `1 + s` and the other
has relative fitness `1`. If its frequency is `p`, the next generation's
frequency is

  `p' = p (1 + s) / (1 + s p)`.

This is the standard haploid selection recursion in an infinite population
with constant fitness. Diploid inheritance is not treated.
-/

namespace Darwin

/-- One generation of haploid selection. -/
def haploidStep (s p : Rat) : Rat :=
  p * (1 + s) / (1 + s * p)

/-- The frequency added in one generation: `p' - p = s p (1 - p) / (1 + s p)`. -/
theorem haploidStep_increment (s p : Rat) (hD : 1 + s * p ≠ 0) :
    haploidStep s p - p = s * p * (1 - p) / (1 + s * p) := by
  unfold haploidStep
  grind

/-- The frequency still missing: `1 - p' = (1 - p) / (1 + s p)`. -/
theorem haploidStep_one_sub (s p : Rat) (hD : 1 + s * p ≠ 0) :
    1 - haploidStep s p = (1 - p) / (1 + s * p) := by
  unfold haploidStep
  grind

theorem one_add_pos {a : Rat} (ha : 0 < a) : 0 < 1 + a := by
  have h1 : (0 : Rat) < 1 := by decide
  have h := (Rat.add_lt_add_left (a := (0 : Rat)) (b := a) (c := 1)).mpr ha
  rw [Rat.add_zero] at h
  exact lt_trans h1 h

theorem one_add_mul_pos {s q : Rat} (hs : 0 < s) (hq : 0 < q) : 0 < 1 + s * q :=
  one_add_pos (Rat.mul_pos hs hq)

/-- For `s > 0` and `p ∈ (0, 1)` the recursion strictly raises the frequency. -/
theorem haploidStep_gt (s q : Rat) (hs : 0 < s) (hq : 0 < q) (hq1 : q < 1) :
    q < haploidStep s q := by
  have hD : 0 < 1 + s * q := one_add_mul_pos hs hq
  have hnum : 0 < s * q * (1 - q) := by
    have h1q : 0 < 1 - q := (Rat.lt_iff_sub_pos q 1).mp hq1
    exact Rat.mul_pos (Rat.mul_pos hs hq) h1q
  have hinc : 0 < haploidStep s q - q := by
    rw [haploidStep_increment s q (Rat.ne_of_gt hD)]
    exact div_pos hnum hD
  exact (Rat.lt_iff_sub_pos q (haploidStep s q)).mpr hinc

/-- The updated frequency stays inside `(0, 1)`. -/
theorem haploidStep_mem_open (s q : Rat) (hs : 0 < s) (hq : 0 < q) (hq1 : q < 1) :
    0 < haploidStep s q ∧ haploidStep s q < 1 := by
  have hD : 0 < 1 + s * q := one_add_mul_pos hs hq
  have hs1 : 0 < 1 + s := one_add_pos hs
  have hpos : 0 < haploidStep s q := by
    unfold haploidStep
    exact div_pos (Rat.mul_pos hq hs1) hD
  have hsub : 0 < 1 - q := (Rat.lt_iff_sub_pos q 1).mp hq1
  have hgap : 0 < 1 - haploidStep s q := by
    rw [haploidStep_one_sub s q (Rat.ne_of_gt hD)]
    exact div_pos hsub hD
  exact ⟨hpos, (Rat.lt_iff_sub_pos (haploidStep s q) 1).mpr hgap⟩

/-- Neutrality (`s = 0`) leaves the frequency unchanged. Variation is not diluted. -/
theorem haploidStep_neutral (q : Rat) : haploidStep 0 q = q := by
  unfold haploidStep
  grind

/-- Frequency after `n` generations of constant haploid selection, starting at `p`. -/
def haploidIter (s p : Rat) : Nat → Rat
  | 0 => p
  | n + 1 => haploidStep s (haploidIter s p n)

theorem haploidIter_neutral (q : Rat) (n : Nat) : haploidIter 0 q n = q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [haploidIter, haploidStep_neutral, ih]

theorem haploidIter_bounds (s p : Rat) (hs : 0 < s) (hp : 0 < p) (hp1 : p < 1) (n : Nat) :
    0 < haploidIter s p n ∧ haploidIter s p n < 1 ∧ p ≤ haploidIter s p n := by
  induction n with
  | zero =>
    exact ⟨hp, hp1, Rat.le_refl⟩
  | succ n ih =>
    have hgt := haploidStep_gt s (haploidIter s p n) hs ih.1 ih.2.1
    have hmem := haploidStep_mem_open s (haploidIter s p n) hs ih.1 ih.2.1
    refine ⟨hmem.1, hmem.2, ?_⟩
    exact Rat.le_trans ih.2.2 (Rat.le_of_lt hgt)

theorem haploidIter_strict_step (s p : Rat) (hs : 0 < s) (hp : 0 < p) (hp1 : p < 1) (n : Nat) :
    haploidIter s p n < haploidIter s p (n + 1) := by
  have b := haploidIter_bounds s p hs hp hp1 n
  simpa [haploidIter] using haploidStep_gt s (haploidIter s p n) hs b.1 b.2.1

/-- The distance to fixation contracts at least geometrically with ratio `1 / (1 + s p)`. -/
theorem haploidIter_gap_le (s p : Rat) (hs : 0 < s) (hp : 0 < p) (hp1 : p < 1) (n : Nat) :
    1 - haploidIter s p n ≤ (1 - p) / (1 + s * p) ^ n := by
  induction n with
  | zero =>
    simp [haploidIter, Rat.pow_zero, Rat.div_def, inv_one, Rat.mul_one]
  | succ n ih =>
    have b := haploidIter_bounds s p hs hp hp1 n
    let q : Rat := haploidIter s p n
    have hD0 : 0 < 1 + s * p := one_add_mul_pos hs hp
    have hDq : 0 < 1 + s * q := one_add_mul_pos hs b.1
    have hden : 1 + s * p ≤ 1 + s * q := by
      have hmul : s * p ≤ s * q :=
        Rat.mul_le_mul_of_nonneg_left b.2.2 (Rat.le_of_lt hs)
      exact (Rat.add_le_add_left (a := s * p) (b := s * q) (c := 1)).mpr hmul
    have hgap_nonneg : 0 ≤ 1 - q := Rat.le_of_lt ((Rat.lt_iff_sub_pos q 1).mp b.2.1)
    have hstep : 1 - haploidStep s q = (1 - q) / (1 + s * q) :=
      haploidStep_one_sub s q (Rat.ne_of_gt hDq)
    have hshrink : (1 - q) / (1 + s * q) ≤ (1 - q) / (1 + s * p) :=
      div_le_div_right_of_le hgap_nonneg hD0 hden
    have hih : (1 - q) / (1 + s * p) ≤ ((1 - p) / (1 + s * p) ^ n) / (1 + s * p) :=
      div_le_div_of_le_of_pos ih hD0
    have hpow :
        ((1 - p) / (1 + s * p) ^ n) / (1 + s * p) = (1 - p) / (1 + s * p) ^ (n + 1) := by
      rw [div_div, ← Rat.pow_succ]
    have hchain : (1 - q) / (1 + s * q) ≤ (1 - p) / (1 + s * p) ^ (n + 1) :=
      Rat.le_trans hshrink (by rw [← hpow]; exact hih)
    change 1 - haploidStep s q ≤ (1 - p) / (1 + s * p) ^ (n + 1)
    rw [hstep]
    exact hchain

/-- The favoured frequency tends to 1. -/
theorem haploidIter_tendsTo_one (s p : Rat) (hs : 0 < s) (hp : 0 < p) (hp1 : p < 1) :
    TendsTo (haploidIter s p) 1 := by
  intro ε hε
  have hδ : 0 < s * p := Rat.mul_pos hs hp
  have h1δ : 0 < 1 / (s * p) := div_pos (by decide : (0 : Rat) < 1) hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (s * p))
  have hkpos : 0 < k := by
    exact Rat.natCast_pos.mp (lt_trans h1δ hk)
  have hkinv : 1 / (k : Rat) < s * p := by
    have hlt := inv_lt_inv_of_lt h1δ hk
    have hleft : (1 / (s * p))⁻¹ = s * p := by
      rw [Rat.div_def, Rat.one_mul, Rat.inv_inv]
    have hright : ((k : Rat))⁻¹ = 1 / (k : Rat) := by
      rw [Rat.div_def, Rat.one_mul]
    rw [← hleft, ← hright]
    exact hlt
  let ρ : Rat := 1 + s * p
  have hρ : 1 + 1 / (k : Rat) < ρ := (Rat.add_lt_add_left (c := 1)).mpr hkinv
  have h1p : 0 < 1 - p := (Rat.lt_iff_sub_pos p 1).mp hp1
  have hthresh : 0 < (k : Rat) * (1 - p) / ε :=
    div_pos (Rat.mul_pos (Rat.natCast_pos.mpr hkpos) h1p) hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((k : Rat) * (1 - p) / ε)
  have hNpos : 0 < N := Rat.natCast_pos.mp (lt_trans hthresh hN)
  refine ⟨N, fun n hn => ?_⟩
  have hnpos : 0 < n := Nat.lt_of_lt_of_le hNpos hn
  have hgap := haploidIter_gap_le s p hs hp hp1 n
  have hbase_nonneg : 0 ≤ 1 + 1 / (k : Rat) := Rat.le_of_lt (one_add_div_pos hkpos)
  have hbern : (n : Rat) / k < (1 + 1 / (k : Rat)) ^ n := by
    have hone : (0 : Rat) < 1 := by decide
    have hlt : (n : Rat) / k < 1 + (n : Rat) / k := by
      have h := (Rat.add_lt_add_left (a := (0 : Rat)) (b := 1) (c := (n : Rat) / k)).mpr hone
      rw [Rat.add_zero, Rat.add_comm] at h
      exact h
    exact lt_of_lt_of_le hlt (bernoulli_inv k n hkpos)
  have hpow : (1 + 1 / (k : Rat)) ^ n < ρ ^ n :=
    pow_lt_pow_of_lt_left hbase_nonneg hρ (Nat.ne_of_gt hnpos)
  have hnk : (n : Rat) / k < ρ ^ n := lt_trans hbern hpow
  have hnkpos : 0 < (n : Rat) / k :=
    div_pos (Rat.natCast_pos.mpr hnpos) (Rat.natCast_pos.mpr hkpos)
  have hquot : (1 - p) / ρ ^ n < (1 - p) / ((n : Rat) / k) :=
    div_lt_div_right_of_lt h1p hnkpos hnk
  have hrew : (1 - p) / ((n : Rat) / k) = (1 - p) * (k : Rat) / (n : Rat) := by
    grind
  have hNle : (N : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn
  have hltn : (k : Rat) * (1 - p) / ε < (n : Rat) := lt_of_lt_of_le hN hNle
  have hmul : (k : Rat) * (1 - p) < ε * (n : Rat) := (Rat.div_lt_iff' hε).mp hltn
  have hmul' : (1 - p) * (k : Rat) < (n : Rat) * ε := by
    rw [Rat.mul_comm (k : Rat) (1 - p), Rat.mul_comm ε (n : Rat)] at hmul
    exact hmul
  have hsmall : (1 - p) * (k : Rat) / (n : Rat) < ε :=
    (Rat.div_lt_iff' (Rat.natCast_pos.mpr hnpos)).mpr hmul'
  have hbound : (1 - p) / ρ ^ n < ε := by
    rw [hrew] at hquot
    exact lt_trans hquot hsmall
  have hle1 : haploidIter s p n ≤ 1 := Rat.le_of_lt (haploidIter_bounds s p hs hp hp1 n).2.1
  have hnonpos : haploidIter s p n - 1 ≤ 0 := by
    have : haploidIter s p n ≤ 0 + 1 := by
      rw [Rat.zero_add]
      exact hle1
    exact (Rat.le_add_iff_sub_le (a := haploidIter s p n) (b := 0) (c := 1)).mp this
  rw [Rat.abs_of_nonpos hnonpos, Rat.neg_sub]
  exact lt_of_le_of_lt hgap hbound

/-- The change `p_n - p` is eventually bounded away from zero.
Selection accumulates a shift that blending, below, does not. -/
theorem haploidIter_change_bounded_away (s p : Rat) (hs : 0 < s) (hp : 0 < p) (hp1 : p < 1) :
    ∃ δ : Rat, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ haploidIter s p n - p := by
  let δ : Rat := (1 - p) / 2
  have hδ : 0 < δ := div_pos ((Rat.lt_iff_sub_pos p 1).mp hp1) (by decide : (0 : Rat) < 2)
  obtain ⟨N, hN⟩ := haploidIter_tendsTo_one s p hs hp hp1 δ hδ
  refine ⟨δ, hδ, N, fun n hn => ?_⟩
  have habs := hN n hn
  have hle1 : haploidIter s p n ≤ 1 := Rat.le_of_lt (haploidIter_bounds s p hs hp hp1 n).2.1
  have hnonpos : haploidIter s p n - 1 ≤ 0 := by
    have : haploidIter s p n ≤ 0 + 1 := by
      rw [Rat.zero_add]
      exact hle1
    exact (Rat.le_add_iff_sub_le (a := haploidIter s p n) (b := 0) (c := 1)).mp this
  rw [Rat.abs_of_nonpos hnonpos, Rat.neg_sub] at habs
  have hlt : δ < haploidIter s p n - p := by
    unfold δ at habs ⊢
    grind
  exact Rat.le_of_lt hlt

end Darwin
