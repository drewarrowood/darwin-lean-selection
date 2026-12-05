import Darwin.Blending

/-
Random blending of a finite population.

Parents are drawn independently and uniformly from the list (with replacement),
and the offspring trait is the parental average. The mean is unchanged and the
population variance is halved. Iterating with no new variation drives the
variance to 0.
-/

namespace Darwin

theorem List.length_pos_of_ne_nil {α : Type} {xs : List α} (h : xs ≠ []) : 0 < xs.length := by
  match xs with
  | [] => exact (h rfl).elim
  | _ :: _ => exact Nat.succ_pos _

theorem sum_map_add {α : Type} (f g : α → Rat) (xs : List α) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil =>
    simp
    rw [Rat.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

theorem sum_map_mul_left {α : Type} (c : Rat) (f : α → Rat) (xs : List α) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil =>
    simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

theorem sum_map_const {α : Type} (c : Rat) (xs : List α) :
    (xs.map (fun _ => c)).sum = (xs.length : Rat) * c := by
  induction xs with
  | nil =>
    simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Rat.natCast_add]
    grind

theorem sum_map_div {α : Type} (c : Rat) (f : α → Rat) (xs : List α) :
    (xs.map fun x => f x / c).sum = (xs.map f).sum / c := by
  induction xs with
  | nil =>
    simp
    rw [Rat.div_def, Rat.zero_mul]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

theorem sum_map_congr {α : Type} {f g : α → Rat} (xs : List α) (h : ∀ x, f x = g x) :
    (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x, ih]

theorem sum_add_add {α : Type} (f g h : α → Rat) (xs : List α) :
    (xs.map fun x => f x + g x + h x).sum =
      (xs.map f).sum + (xs.map g).sum + (xs.map h).sum := by
  rw [sum_map_add (fun x => f x + g x) h xs, sum_map_add f g xs]

theorem sum_flatMap {α : Type} (f : α → List Rat) (xs : List α) :
    (xs.flatMap f).sum = (xs.map fun a => (f a).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [ih]

theorem sum_flatMap_congr {α : Type} (f g : α → List Rat) (xs : List α)
    (h : ∀ a, (f a).sum = (g a).sum) :
    (xs.flatMap f).sum = (xs.flatMap g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x, ih]

theorem length_flatMap_fixed {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ a, (f a).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, h, ih]
    rw [Nat.add_comm n, ← Nat.succ_mul]

/-- Uniform distribution on the list: the average of the entries. -/
def mean (xs : List Rat) : Rat :=
  xs.sum / (xs.length : Rat)

/-- Population variance: the average squared deviation from `mean xs`.
Division is by the length, the variance of a uniform draw from the list. -/
def variance (xs : List Rat) : Rat :=
  (xs.map fun x => (x - mean xs) ^ 2).sum / (xs.length : Rat)

theorem sum_sq_dev (μ : Rat) (xs : List Rat) :
    (xs.map fun x => (x - μ) ^ 2).sum =
      (xs.map fun x => x ^ 2).sum + (-(2 * μ) * xs.sum + (xs.length : Rat) * μ ^ 2) := by
  have hsq : ∀ x, (x - μ) ^ 2 = x ^ 2 + (-(2 * μ) * x + μ ^ 2) := by
    intro x
    grind
  induction xs with
  | nil =>
    simp
    rw [Rat.zero_add, Rat.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, hsq, Rat.natCast_add]
    grind

private theorem centered_raw (Q S n μ : Rat) (hn : n ≠ 0) (hμ : μ = S / n) :
    Q + (-(2 * μ) * S + n * μ ^ 2) = Q - S ^ 2 / n := by
  have : n ≠ 0 := hn
  grind

private theorem div_sub_sq (Q S n : Rat) (hn : n ≠ 0) :
    (Q - S ^ 2 / n) / n = Q / n - (S / n) ^ 2 := by
  have : n ≠ 0 := hn
  grind

theorem variance_eq_raw (xs : List Rat) (hne : xs ≠ []) :
    variance xs = (xs.map fun x => x ^ 2).sum / (xs.length : Rat) - mean xs ^ 2 := by
  have hn0 : (xs.length : Rat) ≠ 0 := natCast_ne_zero_of_pos (List.length_pos_of_ne_nil hne)
  unfold variance
  rw [sum_sq_dev (mean xs) xs]
  rw [centered_raw _ xs.sum _ (mean xs) hn0 rfl]
  rw [div_sub_sq _ xs.sum _ hn0]
  rfl

/-- Every ordered pair of parents, offspring trait equal to the parental average. -/
def pairAverages (xs : List Rat) : List Rat :=
  xs.flatMap fun x => xs.map fun y => (x + y) / 2

theorem pairAverages_length (xs : List Rat) :
    (pairAverages xs).length = xs.length * xs.length := by
  unfold pairAverages
  refine length_flatMap_fixed xs (fun x => xs.map fun y => (x + y) / 2) xs.length ?_
  intro _
  simp

theorem pairAverages_ne_nil {xs : List Rat} (hne : xs ≠ []) : pairAverages xs ≠ [] := by
  intro hempty
  have hlen : (pairAverages xs).length = 0 := by simp [hempty]
  rw [pairAverages_length] at hlen
  have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
  rcases Nat.mul_eq_zero.mp hlen with h0 | h0
  · exact Nat.ne_of_gt hpos h0
  · exact Nat.ne_of_gt hpos h0

theorem sum_halves (xs : List Rat) (x : Rat) :
    (xs.map fun y => (x + y) / 2).sum = (xs.length : Rat) * (x / 2) + xs.sum / 2 := by
  have h : ∀ y, (x + y) / 2 = x / 2 + y / 2 := by
    intro y
    grind
  induction xs with
  | nil =>
    simp
    rw [Rat.zero_add, Rat.div_def, Rat.zero_mul]
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, h, Rat.natCast_add]
    grind

private theorem half_sum (n S : Rat) : (n / 2) * S + n * (S / 2) = n * S := by
  grind

theorem sum_map_id (xs : List Rat) : (xs.map fun y => y).sum = xs.sum := by
  induction xs <;> simp

theorem pairAverages_sum (xs : List Rat) :
    (pairAverages xs).sum = (xs.length : Rat) * xs.sum := by
  unfold pairAverages
  rw [sum_flatMap, sum_map_congr xs (fun x => sum_halves xs x)]
  rw [sum_map_add (fun x => (xs.length : Rat) * (x / 2)) (fun _ => xs.sum / 2) xs]
  have hscale : ∀ x, (xs.length : Rat) * (x / 2) = ((xs.length : Rat) / 2) * x := by
    intro x
    grind
  rw [sum_map_congr xs hscale, sum_map_mul_left, sum_map_const, sum_map_id]
  exact half_sum (xs.length : Rat) xs.sum

/-- Blending preserves the population mean. -/
theorem mean_pairAverages (xs : List Rat) (hne : xs ≠ []) :
    mean (pairAverages xs) = mean xs := by
  have hn0 : (xs.length : Rat) ≠ 0 := natCast_ne_zero_of_pos (List.length_pos_of_ne_nil hne)
  unfold mean
  rw [pairAverages_sum, pairAverages_length, Rat.natCast_mul]
  have : (xs.length : Rat) ≠ 0 := hn0
  grind

theorem sum_sq_row (xs : List Rat) (x : Rat) :
    (xs.map fun y => ((x + y) / 2) ^ 2).sum =
      (xs.length : Rat) * (x ^ 2 / 4) + (xs.map fun y => y ^ 2).sum / 4 + (x * xs.sum) / 2 := by
  have hsq : ∀ y, ((x + y) / 2) ^ 2 = x ^ 2 / 4 + y ^ 2 / 4 + (x * y) / 2 := by
    intro y
    grind
  rw [sum_map_congr xs hsq]
  rw [sum_add_add (fun _ => x ^ 2 / 4) (fun y => y ^ 2 / 4) (fun y => (x * y) / 2) xs]
  rw [sum_map_const, sum_map_div, sum_map_div, sum_map_mul_left, sum_map_id]

private theorem rows_algebra (n Q S : Rat) :
    n * (Q / 4) + n * (Q / 4) + (S / 2) * S = n * Q / 2 + S ^ 2 / 2 := by
  grind

private theorem sum_mul_div_two (S : Rat) (xs : List Rat) :
    (xs.map fun x => (x * S) / 2).sum = (S / 2) * xs.sum := by
  have h : ∀ x, (x * S) / 2 = (S / 2) * x := by
    intro x
    grind
  rw [sum_map_congr xs h, sum_map_mul_left, sum_map_id]

theorem sum_sq_rows (xs : List Rat) :
    (xs.map fun x =>
        (xs.length : Rat) * (x ^ 2 / 4) + (xs.map fun y => y ^ 2).sum / 4 + (x * xs.sum) / 2).sum =
      (xs.length : Rat) * (xs.map fun y => y ^ 2).sum / 2 + xs.sum ^ 2 / 2 := by
  rw [sum_add_add
        (fun x => (xs.length : Rat) * (x ^ 2 / 4))
        (fun _ => (xs.map fun y => y ^ 2).sum / 4)
        (fun x => (x * xs.sum) / 2)
        xs]
  rw [sum_map_mul_left, sum_map_div, sum_map_const, sum_mul_div_two]
  exact rows_algebra (xs.length : Rat) ((xs.map fun y => y ^ 2).sum) xs.sum

private theorem map_avg_sq (x : Rat) (xs : List Rat) :
    ((xs.map fun y => (x + y) / 2).map fun z => z ^ 2) =
      xs.map fun y => ((x + y) / 2) ^ 2 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp [ih]

theorem pairAverages_sum_sq (xs : List Rat) :
    ((pairAverages xs).map fun z => z ^ 2).sum =
      (xs.length : Rat) * (xs.map fun x => x ^ 2).sum / 2 + xs.sum ^ 2 / 2 := by
  unfold pairAverages
  rw [List.map_flatMap]
  have hflat := sum_flatMap_congr
      (fun x => (xs.map fun y => (x + y) / 2).map fun z => z ^ 2)
      (fun x => xs.map fun y => ((x + y) / 2) ^ 2)
      xs
      (fun x => by rw [map_avg_sq])
  rw [hflat, sum_flatMap]
  have hrows := sum_map_congr xs (fun x => sum_sq_row xs x)
  rw [hrows]
  exact sum_sq_rows xs

private theorem raw_pair_halves (Q S n : Rat) (hn : n ≠ 0) :
    ((n * Q) / 2 + S ^ 2 / 2) / (n * n) - (S / n) ^ 2 =
      (Q / n - (S / n) ^ 2) / 2 := by
  have : n ≠ 0 := hn
  grind

/-- One generation of random blending halves the population variance. -/
theorem variance_pairAverages (xs : List Rat) (hne : xs ≠ []) :
    variance (pairAverages xs) = variance xs / 2 := by
  have hn0 : (xs.length : Rat) ≠ 0 := natCast_ne_zero_of_pos (List.length_pos_of_ne_nil hne)
  rw [variance_eq_raw (pairAverages xs) (pairAverages_ne_nil hne), variance_eq_raw xs hne,
    mean_pairAverages xs hne]
  rw [pairAverages_sum_sq, pairAverages_length, Rat.natCast_mul]
  have hm : mean xs = xs.sum / (xs.length : Rat) := rfl
  rw [hm]
  exact raw_pair_halves
    ((xs.map fun x => x ^ 2).sum) xs.sum (xs.length : Rat) hn0

/-- The population after `n` rounds of random blending, with no new variation. -/
def blendGenerations (xs : List Rat) : Nat → List Rat
  | 0 => xs
  | n + 1 => pairAverages (blendGenerations xs n)

theorem blendGenerations_ne_nil (xs : List Rat) (hne : xs ≠ []) (n : Nat) :
    blendGenerations xs n ≠ [] := by
  induction n with
  | zero =>
    simpa [blendGenerations] using hne
  | succ n ih =>
    exact pairAverages_ne_nil ih

theorem variance_blendGenerations (xs : List Rat) (hne : xs ≠ []) (n : Nat) :
    variance (blendGenerations xs n) = variance xs / (2 : Rat) ^ n := by
  induction n with
  | zero =>
    unfold blendGenerations
    rw [Rat.pow_zero, Rat.div_def, inv_one, Rat.mul_one]
  | succ n ih =>
    have hne' : blendGenerations xs n ≠ [] := blendGenerations_ne_nil xs hne n
    rw [blendGenerations, variance_pairAverages _ hne', ih, div_div, ← Rat.pow_succ]

/-- With no new variation, random blending drives the population variance to 0. -/
theorem variance_blendGenerations_tendsTo_zero (xs : List Rat) (hne : xs ≠ []) :
    TendsTo (fun n => variance (blendGenerations xs n)) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := blendDeviation_tendsTo_zero (variance xs) ε hε
  refine ⟨N, fun n hn => ?_⟩
  show (variance (blendGenerations xs n) - 0).abs < ε
  rw [variance_blendGenerations xs hne n, ← blendDeviation_eq]
  exact hN n hn

end Darwin
