module

public import Kakeya.Ninety153Endpoint

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace Kakeya.Ninety159

open Kakeya.Conditional Kakeya.Eighty4 Kakeya.Ninety21 Kakeya.Ninety109

/-- At small thickness, the total tube volume and the pointwise bound on
multiplicity suffice for the moment estimate. -/
theorem tube_family_moment_le_of_small_thickness
    {T : Type*} [Fintype T] {d : ℕ} {A : ℝ≥0}
    (f : TubeFamily T d A) (hδ : f.δ ≤ 1)
    (hSmall : (Fintype.card T : ℝ) ^ 2 * f.δ ^ (d + 1) ≤ 1) :
    let n : ℕ := d + 2
    let p : ℝ := (n : ℝ) / ((n : ℝ) - 1)
    (∫ x, tubeMultiplicity f.tube x ^ p ∂volume) ≤ 3 * tripleRadiusTransverseCoefficient d := by
  classical
  dsimp only
  let p : ℝ := ((d + 2 : ℕ) : ℝ) / (((d + 2 : ℕ) : ℝ) - 1)
  change (∫ x, tubeMultiplicity f.tube x ^ p ∂volume) ≤ _
  have hn : (2 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ d + 2 by omega)
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  have hp₂ : p ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
  rw [← Ninety153.integral_on_support_eq f p hp]
  let μ := f.supportVolume
  let N : ℝ := Fintype.card T
  let K := 3 * tripleRadiusTransverseCoefficient d
  have hK : 0 ≤ K := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have hMass := Ninety153.tube_mass_sum_le μ f.tube (d + 1) f.δ K
    (N * f.δ ^ (d + 1)) hK (Ninety153.tube_mass_le f μ f.supportVolume_le hδ) le_rfl
  have hPoint (x : Space (d + 2)) : tubeMultiplicity f.tube x ^ p ≤ N * tubeMultiplicity f.tube x := by
    have hx := tubeMultiplicity_nonneg f.tube x
    by_cases hz : tubeMultiplicity f.tube x = 0
    · rw [hz, Real.zero_rpow hp.ne', mul_zero]
    have hx₁ : 1 ≤ tubeMultiplicity f.tube x := by
      rw [tubeMultiplicity_eq_count] at hz ⊢
      exact_mod_cast (show 1 ≤ finiteTubeCount f.tube x by
        by_contra! h
        exact hz (by rw [show finiteTubeCount f.tube x = 0 by omega, Nat.cast_zero]))
    calc
      _ ≤ tubeMultiplicity f.tube x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx₁ hp₂
      _ = tubeMultiplicity f.tube x * tubeMultiplicity f.tube x := by
        rw [Real.rpow_two, pow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_right (tubeMultiplicity_le_card f.tube x) hx
  have hSum : Integrable (tubeMultiplicity f.tube) μ :=
    integrable_finsetSum Finset.univ fun t _ => chi_integrable μ _ (f.measurable t)
  calc
    (∫ x, tubeMultiplicity f.tube x ^ p ∂μ) ≤ ∫ x, N * tubeMultiplicity f.tube x ∂μ :=
      integral_mono (tubeMoment_integrable μ f.tube f.measurable p hp.le) (hSum.const_mul N) hPoint
    _ = N * ∑ t, mass μ (f.tube t) := by
      rw [integral_const_mul]
      congr 1
      unfold tubeMultiplicity mass
      exact integral_finsetSum Finset.univ fun t _ => chi_integrable μ _ (f.measurable t)
    _ ≤ N * (K * (N * f.δ ^ (d + 1))) := mul_le_mul_of_nonneg_left hMass (Nat.cast_nonneg _)
    _ = K * (N ^ 2 * f.δ ^ (d + 1)) := by ring
    _ ≤ K := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hSmall hK

end Kakeya.Ninety159
