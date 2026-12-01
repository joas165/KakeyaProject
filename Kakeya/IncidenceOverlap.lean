module
public import Mathlib

@[expose] public section

namespace Kakeya.Ninety109

open scoped BigOperators NNReal

/-- The upper-triangular overlap bound over the labels themselves. -/
def GlobalOrderedOverlapBound {T L : Type*} [DecidableEq T] [LinearOrder L]
    (K : ℝ) (R : Finset L) (I : L → Finset T) : Prop :=
  (∑ i ∈ R, ∑ j ∈ R.filter (fun j => i < j), ((I i ∩ I j).card : ℝ)) ≤
    K * ∑ i ∈ R, ((I i).card : ℝ)

/-- Cauchy–Schwarz on the union of the incidence sets. -/
theorem incidence_union_cauchy_schwarz {T L : Type*} [DecidableEq T]
    [LinearOrder L] (R : Finset L) (I : L → Finset T) :
    (∑ i ∈ R, ((I i).card : ℝ)) ^ 2 ≤ (R.biUnion I).card *
      ((∑ i ∈ R, ((I i).card : ℝ)) +
        2 * ∑ i ∈ R, ∑ j ∈ R.filter (fun j => i < j), ((I i ∩ I j).card : ℝ)) := by
  classical
  let U := R.biUnion I
  let a (i : L) (ℓ : T) : ℝ := if ℓ ∈ I i then 1 else 0
  let w (i j : L) := ((I i ∩ I j).card : ℝ)
  let upper (i j : L) := if i < j then w i j else 0
  let mass := ∑ i ∈ R, ((I i).card : ℝ)
  let pairs := ∑ i ∈ R, ∑ j ∈ R, upper i j
  have hsub (i) (hi : i ∈ R) : I i ⊆ U := fun _ h => Finset.mem_biUnion.mpr ⟨i, hi, h⟩
  have ha (i) (hi : i ∈ R) : ∑ ℓ ∈ U, a i ℓ = ((I i).card : ℝ) := by
    rw [show (∑ ℓ ∈ U, a i ℓ) = ∑ ℓ ∈ U.filter (fun ℓ => ℓ ∈ I i), (1 : ℝ) by
      simp only [Finset.sum_filter, a]]
    rw [show U.filter (fun ℓ => ℓ ∈ I i) = I i by
      ext ℓ
      simp only [Finset.mem_filter]
      exact and_iff_right_of_imp (fun h => hsub i hi h)]
    simp
  have hw (i j) (hi : i ∈ R) : ∑ ℓ ∈ U, a i ℓ * a j ℓ = w i j := by
    calc
      _ = ∑ ℓ ∈ U, if ℓ ∈ I i ∩ I j then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro ℓ _
        by_cases hi : ℓ ∈ I i <;> by_cases hj : ℓ ∈ I j <;> simp [a, hi, hj]
      _ = _ := by
        rw [← Finset.sum_filter]
        have he : U.filter (fun ℓ => ℓ ∈ I i ∩ I j) = I i ∩ I j := by
          ext ℓ
          simp only [Finset.mem_filter]
          exact and_iff_right_of_imp (fun h => hsub i hi (Finset.mem_inter.mp h).1)
        rw [he]
        simp [w]
  have hsplit (i j) : w i j = (if i = j then ((I i).card : ℝ) else 0) +
      upper i j + upper j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [upper, h, h.ne, not_lt_of_gt h]
    · simp [upper, w]
    · simp [upper, w, h, h.ne', not_lt_of_gt h, Finset.inter_comm]
  have hsw : (∑ i ∈ R, ∑ j ∈ R, upper j i) = pairs := Finset.sum_comm
  have hall : ∑ i ∈ R, ∑ j ∈ R, w i j = mass + 2 * pairs := by
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hsw]
    have hdiag (i) (hi : i ∈ R) :
        (∑ j ∈ R, if i = j then ((I i).card : ℝ) else 0) = (I i).card := by simp [hi]
    rw [Finset.sum_congr rfl hdiag]
    change mass + pairs + pairs = _
    ring
  let degree (ℓ : T) := ∑ i ∈ R, a i ℓ
  have hmass : ∑ ℓ ∈ U, degree ℓ = mass := by
    unfold degree
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl ha
  have hsquare : ∑ ℓ ∈ U, (degree ℓ) ^ 2 = mass + 2 * pairs := by
    rw [← hall]
    unfold degree
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => hw i j hi)
  have hcs := sq_sum_le_card_mul_sum_sq (s := U) (f := degree)
  rw [hmass, hsquare] at hcs
  simpa only [mass, pairs, upper, w, Finset.sum_filter, U] using hcs

/-- The manuscript's lower bound for the incidence union. -/
theorem incidence_union_lower_bound {T L : Type*} [DecidableEq T] [LinearOrder L]
    (R : Finset L) (I : L → Finset T) :
    (∑ i ∈ R, ((I i).card : ℝ)) ^ 2 /
      ((∑ i ∈ R, ((I i).card : ℝ)) +
        2 * ∑ i ∈ R, ∑ j ∈ R.filter (fun j => i < j), ((I i ∩ I j).card : ℝ)) ≤
      (R.biUnion I).card := by
  let denominator := (∑ i ∈ R, ((I i).card : ℝ)) +
    2 * ∑ i ∈ R, ∑ j ∈ R.filter (fun j => i < j), ((I i ∩ I j).card : ℝ)
  change _ / denominator ≤ _
  have hden : 0 ≤ denominator := by dsimp [denominator]; positivity
  rcases hden.eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]
    positivity
  · exact (div_le_iff₀ hpos).2 (incidence_union_cauchy_schwarz R I)

theorem incidence_sum_of_global_ordered_overlap {T L : Type*} [Fintype T] [DecidableEq T]
    [LinearOrder L] (K : ℝ≥0) (R : Finset L) (I : L → Finset T)
    (happ : GlobalOrderedOverlapBound K R I) :
    ∑ i ∈ R, ((I i).card : ℝ) ≤ (1 + 2 * (K : ℝ)) * Fintype.card T := by
  let mass := ∑ i ∈ R, ((I i).card : ℝ)
  let pairs := ∑ i ∈ R, ∑ j ∈ R.filter (fun j => i < j), ((I i ∩ I j).card : ℝ)
  have hpair : pairs ≤ (K : ℝ) * mass := happ
  have hcs : mass ^ 2 ≤ (Fintype.card T : ℝ) * (mass + 2 * pairs) := by
    apply (incidence_union_cauchy_schwarz R I).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_univ (R.biUnion I)
  change mass ≤ _
  by_cases hm : mass = 0
  · have hK : 0 ≤ (K : ℝ) :=
      K.coe_nonneg
    rw [hm]; positivity
  · have hpos : 0 < mass :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (Ne.symm hm)
    apply le_of_mul_le_mul_right ?_ hpos
    nlinarith [mul_le_mul_of_nonneg_left hpair (Nat.cast_nonneg (Fintype.card T) : (0 : ℝ) ≤ _)]

end Kakeya.Ninety109
