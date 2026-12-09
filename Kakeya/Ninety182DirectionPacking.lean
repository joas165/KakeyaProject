module

public import Kakeya.Ninety109TubeFamily
public import Kakeya.Ninety159ShellPacking
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open scoped NNReal

namespace Kakeya.Ninety182

open Kakeya.Ninety21 Kakeya.Ninety109

/-- The direction normalization used in Step 1 follows from packing the
separated unit directions on the unit sphere. -/
theorem card_mul_delta_pow_le_of_separated_directions {T : Type*} [Fintype T] {d : ℕ}
    (direction : T → Space (d + 2)) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hUnit : ∀ i, ‖direction i‖ = 1)
    (hSep : ∀ i j, i ≠ j → δ ≤ dist (direction i) (direction j)) :
    (Fintype.card T : ℝ) * δ ^ (d + 1) ≤ 2 * (d + 2 : ℝ) * 3 ^ (d + 1) := by
  have hCard := Ninety159.euclidean_sphere_card_le (k := d + 1) Finset.univ direction 0
    hδ (show (0 : ℝ) ≤ 1 by norm_num) (fun i _ => by simpa using hUnit i)
    (fun i _ j _ hij => hSep i j hij)
  have hBase : 1 + 2 * 1 / δ ≤ 3 / δ := by
    apply (le_div_iff₀ hδ).2
    rw [add_mul, one_mul, div_mul_cancel₀ _ hδ.ne']
    linarith
  have hCard' : (Fintype.card T : ℝ) ≤ 2 * (d + 2 : ℝ) * (3 / δ) ^ (d + 1) := by
    refine (by simpa only [Finset.card_univ, Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two] using hCard : (Fintype.card T : ℝ) ≤
        2 * (d + 2 : ℝ) * (1 + 2 * 1 / δ) ^ (d + 1)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBase _) (by positivity)
  calc
    (Fintype.card T : ℝ) * δ ^ (d + 1) ≤
        (2 * (d + 2 : ℝ) * (3 / δ) ^ (d + 1)) * δ ^ (d + 1) :=
      mul_le_mul_of_nonneg_right hCard' (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hδ.ne']

/-- A dimension-dependent scale parameter for the project's unit-tube model. -/
def directionPackingScale (d : ℕ) : ℝ≥0 := 6 * (d + 2 : ℝ≥0)

/-- Construct the project's tube family from separated unit directions.
The scale field is supplied by spherical packing. -/
def tubeFamilyOfSeparatedDirections {T : Type*} [Fintype T] {d : ℕ}
    (center direction : T → Space (d + 2)) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hUnit : ∀ i, ‖direction i‖ = 1)
    (hSep : ∀ i j, i ≠ j → δ ≤ dist (direction i) (direction j)) :
    TubeFamily T d (directionPackingScale d) where
  center := center
  direction := direction
  δ := δ
  positive := hδ
  unit := hUnit
  separated := hSep
  scale := by
    apply le_of_pow_le_pow_left₀ (n := d + 1) (Nat.succ_ne_zero d)
      (directionPackingScale d).coe_nonneg
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    have hExponent : (1 : ℝ) / (((d + 2 : ℕ) : ℝ) - 1) * ((d + 1 : ℕ) : ℝ) = 1 := by
      push_cast
      rw [show (d : ℝ) + 2 - 1 = d + 1 by ring]
      field_simp
    rw [hExponent, Real.rpow_one, mul_comm]
    have hFactor : (1 : ℝ) ≤ 2 * (d + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
    calc
      (Fintype.card T : ℝ) * δ ^ (d + 1) ≤ 2 * (d + 2 : ℝ) * 3 ^ (d + 1) :=
        card_mul_delta_pow_le_of_separated_directions direction hδ hδ₁ hUnit hSep
      _ ≤ (2 * (d + 2 : ℝ)) ^ (d + 1) * 3 ^ (d + 1) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hFactor (Nat.succ_ne_zero d)) (by positivity)
      _ = (directionPackingScale d : ℝ) ^ (d + 1) := by
        rw [← mul_pow]
        congr 1
        simp [directionPackingScale]
        ring

end Kakeya.Ninety182
