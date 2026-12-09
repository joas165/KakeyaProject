module

public import Kakeya.Ninety159ShellPacking
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open scoped NNReal

namespace Kakeya.Ninety182

/-- Fixed-radius packing in revision 182, with a radial tolerance of `δ`.
The disjoint balls of radius `η / 2` lie in an annulus of width at most
`2 * δ + η`, even when the inner radius is zero. -/
theorem euclidean_thin_annulus_card_le {k : ℕ} {I : Type*}
    (J : Finset I) (point : I → EuclideanSpace ℝ (Fin (k + 1)))
    (root : EuclideanSpace ℝ (Fin (k + 1)))
    {η s δ : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hFar : ∀ j ∈ J, s - δ ≤ dist (point j) root)
    (hNear : ∀ j ∈ J, dist (point j) root ≤ s + δ)
    (hSep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → η ≤ dist (point i) (point j)) :
    (J.card : ℝ) ≤ 2 * (k + 1 : ℝ) * (1 + 2 * δ / η) * (1 + 2 * (s + δ) / η) ^ k := by
  let a := η / 2
  let inner := max 0 (s - δ - a)
  let outer := s + δ + a
  have ha : 0 < a := half_pos hη
  have hInnerNonneg : 0 ≤ inner := le_max_left _ _
  have hOuterPos : 0 < outer := by dsimp [outer]; positivity
  have hInner : inner ≤ outer := max_le hOuterPos.le (by dsimp [outer]; linarith)
  have hWidth : outer - inner ≤ 2 * (δ + a) := by
    have h := le_max_right 0 (s - δ - a)
    dsimp [inner, outer]
    linarith
  have hAnnulus : (J.card : ℝ) * a ^ (k + 1) + inner ^ (k + 1) ≤ outer ^ (k + 1) :=
    Ninety159.euclidean_annulus_card_mul_le J point root ha (by linarith) (by positivity)
      hFar hNear (fun i hi j hj hij => by dsimp [a]; linarith [hSep i hi j hj hij])
  have hPower := abs_pow_sub_pow_le outer inner (k + 1)
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hInnerNonneg hInner _)),
    abs_of_nonneg (sub_nonneg.mpr hInner), abs_of_nonneg hOuterPos.le,
    abs_of_nonneg hInnerNonneg, max_eq_left hInner, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one] at hPower
  have hOuterRatio : outer / a = 1 + 2 * (s + δ) / η := by
    dsimp [outer, a]
    field_simp [hη.ne']
    ring
  have hWidthRatio : (δ + a) / a = 1 + 2 * δ / η := by
    dsimp [a]
    field_simp [hη.ne']
    ring
  calc
    (J.card : ℝ) ≤ (2 * (δ + a) * (k + 1 : ℝ) * outer ^ k) / a ^ (k + 1) := by
      apply (le_div_iff₀ (pow_pos ha _)).2
      exact (le_sub_iff_add_le.2 hAnnulus).trans (hPower.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWidth (by positivity))
          (by positivity)))
    _ = 2 * (k + 1 : ℝ) * ((δ + a) / a) * (outer / a) ^ k := by
      rw [pow_succ a k, div_pow outer a k]
      field_simp [ha.ne']
    _ = _ := by rw [hWidthRatio, hOuterRatio]

/-- Separation at half the radial tolerance gives growth with the radius
to the power one less than the dimension. -/
theorem euclidean_thin_annulus_card_le_of_delta_sep {k : ℕ} {I : Type*}
    (J : Finset I) (point : I → EuclideanSpace ℝ (Fin (k + 1)))
    (root : EuclideanSpace ℝ (Fin (k + 1)))
    {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ)
    (hFar : ∀ j ∈ J, s - δ ≤ dist (point j) root)
    (hNear : ∀ j ∈ J, dist (point j) root ≤ s + δ)
    (hSep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → δ / 2 ≤ dist (point i) (point j)) :
    (J.card : ℝ) ≤ 10 * (k + 1 : ℝ) * 5 ^ k * (1 + s / δ) ^ k := by
  have h := euclidean_thin_annulus_card_le J point root (half_pos hδ) hs hδ.le hFar hNear hSep
  have hWidth : 1 + 2 * δ / (δ / 2) = 5 := by
    field_simp [hδ.ne']
    ring
  have hRadius : 1 + 2 * (s + δ) / (δ / 2) ≤ 5 * (1 + s / δ) := by
    have hRatio : 1 + 2 * (s + δ) / (δ / 2) = 5 + 4 * (s / δ) := by
      field_simp [hδ.ne']
      ring
    rw [hRatio]
    linarith [div_nonneg hs hδ.le]
  rw [hWidth] at h
  calc
    (J.card : ℝ) ≤ 2 * (k + 1 : ℝ) * 5 * (1 + 2 * (s + δ) / (δ / 2)) ^ k := h
    _ ≤ 2 * (k + 1 : ℝ) * 5 * (5 * (1 + s / δ)) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRadius _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- A radial band contained at scale `ρ` has bounded occupancy when the
points are separated at that scale. -/
theorem euclidean_thin_annulus_card_le_of_scale {k : ℕ} {I : Type*}
    (J : Finset I) (point : I → EuclideanSpace ℝ (Fin (k + 1)))
    (root : EuclideanSpace ℝ (Fin (k + 1)))
    {c ρ K s δ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hScale : s + δ ≤ K * ρ)
    (hFar : ∀ j ∈ J, s - δ ≤ dist (point j) root)
    (hNear : ∀ j ∈ J, dist (point j) root ≤ s + δ)
    (hSep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → c * ρ / 2 ≤ dist (point i) (point j)) :
    (J.card : ℝ) ≤ 2 * (k + 1 : ℝ) * (1 + 4 * K / c) ^ (k + 1) := by
  let η := c * ρ / 2
  have hη : 0 < η := half_pos (mul_pos hc hρ)
  have hRatio : 2 * (K * ρ) / η = 4 * K / c := by
    dsimp [η]
    field_simp [hc.ne', hρ.ne']
    ring
  have hBase : 1 + 2 * (s + δ) / η ≤ 1 + 4 * K / c := by
    rw [← hRatio]
    exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hScale (by norm_num : (0 : ℝ) ≤ 2)) hη.le) 1
  have hWidth : 1 + 2 * δ / η ≤ 1 + 2 * (s + δ) / η := by
    exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs) (by norm_num : (0 : ℝ) ≤ 2)) hη.le) 1
  calc
    (J.card : ℝ) ≤ 2 * (k + 1 : ℝ) * (1 + 2 * δ / η) * (1 + 2 * (s + δ) / η) ^ k :=
      euclidean_thin_annulus_card_le J point root hη hs hδ hFar hNear hSep
    _ ≤ 2 * (k + 1 : ℝ) * (1 + 4 * K / c) * (1 + 4 * K / c) ^ k := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hWidth.trans hBase) (by positivity))
        (pow_le_pow_left₀ (by positivity) hBase _) (by positivity)
        (mul_nonneg (by positivity) (le_trans (by positivity) hBase))
    _ = _ := by rw [pow_succ']; ring

noncomputable def thinShellPackingConstant (k : ℕ) (c : ℝ≥0) : ℝ≥0 :=
  2 * (k + 1 : ℝ≥0) * (1 + 8 / c) ^ (k + 1)

/-- A shell of width at most its inner radius has a uniform cardinality
bound when its points are separated at the scale of that radius. -/
theorem euclidean_thin_shell_card_le {k : ℕ} {I : Type*}
    (J : Finset I) (point : I → EuclideanSpace ℝ (Fin (k + 1)))
    (root : EuclideanSpace ℝ (Fin (k + 1)))
    {c : ℝ≥0} {r δ : ℝ} (hc : 0 < c) (_hc₁ : c ≤ 1) (hr : 0 < r) (hδ : δ ≤ r)
    (hFar : ∀ j ∈ J, r ≤ dist (point j) root)
    (hNear : ∀ j ∈ J, dist (point j) root ≤ r + δ)
    (hSep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (c : ℝ) * r ≤ dist (point i) (point j)) :
    (J.card : ℝ) ≤ (thinShellPackingConstant k c : ℝ) := by
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have hWidth : r + max 0 δ ≤ 2 * r := by
    linarith [max_le hr.le hδ]
  have h := euclidean_thin_annulus_card_le_of_scale J point root hcR hr hr.le
    (le_max_left 0 δ) hWidth
    (fun j hj => (sub_le_self r (le_max_left 0 δ)).trans (hFar j hj))
    (fun j hj => (hNear j hj).trans (add_le_add_right (le_max_right 0 δ) r))
    (fun i hi j hj hij => (show (c : ℝ) * r / 2 ≤ (c : ℝ) * r by
      linarith [mul_nonneg hcR.le hr.le]).trans (hSep i hi j hj hij))
  push_cast [thinShellPackingConstant]
  norm_num at h ⊢
  exact h

end Kakeya.Ninety182
