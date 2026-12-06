module

public import Kakeya.Ninety153Shells
public import Kakeya.Ninety153PairGeometry

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace Kakeya.Ninety153

open Kakeya.Conditional Kakeya.Eighty4 Kakeya.Ninety21 Kakeya.Ninety109 Kakeya.Ninety152

noncomputable def pairConstant (d : ℕ) (A : ℝ≥0) : ℝ≥0 :=
  2 * 67 ^ (d + 1) + (32 * A) ^ (d + 1)

noncomputable abbrev radiusConstant (d : ℕ) (A : ℝ≥0) : ℝ≥0 := 1 + pairConstant d A

noncomputable def volumeConstant (d : ℕ) (A : ℝ≥0) : ℝ≥0 :=
  ⟨(3 + 2 * (radiusConstant d A : ℝ)) * tripleRadiusTransverseCoefficient d *
    (A : ℝ) ^ (d + 1), by
      have : 0 ≤ tripleRadiusTransverseCoefficient d := ENNReal.toReal_nonneg
      positivity⟩

variable {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T] {d : ℕ} {A : ℝ≥0}
    (f : TubeFamily T d A)

theorem radiusConstant_pos : 0 < radiusConstant d A := by
  unfold radiusConstant
  positivity

/-- Localize every exact piece using the two-point bound for the original tubes. -/
noncomputable abbrev cylinderLevel (m : DyadicIndex (Fintype.card T)) :=
  cylinderLevel_of_pair_overlap f f.supportVolume f.supportVolume_le m
    (radiusConstant d A) (by exact_mod_cast radiusConstant_pos (d := d) (A := A)) (by
      intro x y hD _
      refine (f.two_point_overlap_all x y hD).trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hs : (1 : ℝ) ≤ (radiusConstant d A : ℝ) := by
        change (1 : ℝ) ≤ (↑((1 : ℝ≥0) + pairConstant d A) : ℝ)
        simp
      have h := le_self_pow₀ hs (Nat.succ_ne_zero d)
      refine le_trans ?_ h
      change (pairConstant d A : ℝ) ≤ (↑((1 : ℝ≥0) + pairConstant d A) : ℝ)
      simp)

omit [Nonempty T] in
private theorem integral_on_support_eq (p : ℝ) (hp : 0 < p) :
    (∫ x, tubeMultiplicity f.tube x ^ p ∂f.supportVolume) =
      ∫ x, tubeMultiplicity f.tube x ^ p ∂volume := by
  have hMeas : MeasurableSet (⋃ i, f.tube i) := MeasurableSet.iUnion f.measurable
  rw [TubeFamily.supportVolume, ← integral_indicator hMeas]
  congr 1
  funext x
  by_cases hx : x ∈ ⋃ i, f.tube i
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    have hnone : ∀ i, x ∉ f.tube i := fun i hi => hx (Set.mem_iUnion.mpr ⟨i, hi⟩)
    rw [show tubeMultiplicity f.tube x = 0 by simp [tubeMultiplicity, chi, hnone],
      Real.zero_rpow hp.ne']

/-- The cylinder endpoint for a concrete tube family. The geometric inputs on the
constructed representatives are separation in the two shell ranges and the
overlap budget on the residual short-distance pairs. -/
theorem logarithmic_squared_norm_of_tube_family
    (hδ : f.δ ≤ 1) (c residualConstant : ℝ≥0) (hc : 0 < c)
    (shells : ∀ m : DyadicIndex (Fintype.card T), 0 < m.val →
      SeparatedCylinderShells (cylinderLevel f m) f.δ (radiusConstant d A) c residualConstant) :
    let n : ℕ := d + 2
    let p : ℝ := (n : ℝ) / ((n : ℝ) - 1)
    (∫ x, tubeMultiplicity f.tube x ^ p ∂volume) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ((2 : ℝ) ^ p * ((volumeConstant d A : ℝ) *
        (1 + 2 * (shellOverlapConstant (d + 1) (radiusConstant d A) c
          (pairConstant d A) residualConstant : ℝ≥0))) *
        ((Nat.log 2 (Fintype.card T) + 1 : ℕ) : ℝ) ^ 2) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
  let σ := radiusConstant d A
  let V (m : DyadicIndex (Fintype.card T)) :=
    (2 * tripleRadiusTransverseCoefficient d) *
      cylinderRadius σ (dyadicScale (Fintype.card T) m) (d + 1) * f.δ ^ (d + 1)
  have hσ : 0 < σ := radiusConstant_pos
  have hσR : 0 < (σ : ℝ) := by exact_mod_cast hσ
  have hδpos := f.positive
  have hcoef : 0 ≤ tripleRadiusTransverseCoefficient d := ENNReal.toReal_nonneg
  have hPacking : 0 ≤ (A : ℝ) ^ (d + 1) := by positivity
  have h := logarithmic_squared_norm_of_cylinders f.supportVolume f.tube (d + 2) (by omega)
    (volumeConstant d A) (shellOverlapConstant (d + 1) σ c (pairConstant d A) residualConstant)
    V f.measurable
    (by
      apply (tube_family_mass_sum_le f f.supportVolume f.supportVolume_le hδ).trans
      change _ ≤ (3 + 2 * (σ : ℝ)) * tripleRadiusTransverseCoefficient d * (A : ℝ) ^ (d + 1)
      gcongr
      linarith)
    (fun m _ => cylinderLevel f m)
    (fun m => by
      have hr := cylinderRadius_pos (d + 1) hσR (dyadicScale_pos _ m)
      dsimp [V]
      positivity)
    (by
      intro m _
      apply (normalized_cylinder_volume d (dyadicScale_pos _ m) _ f.δ (σ : ℝ)
        (2 * tripleRadiusTransverseCoefficient d) _ (by positivity) f.normalization).trans
      change _ ≤ (3 + 2 * (σ : ℝ)) * tripleRadiusTransverseCoefficient d * (A : ℝ) ^ (d + 1)
      have hpos := mul_nonneg hcoef hPacking
      nlinarith)
    (fun m hm => overlap_of_manuscript_shells (cylinderLevel f m) (by omega)
      f.δ f.positive σ c (pairConstant d A) residualConstant hσ hc (shells m hm)
      (fun i _ j _ hD => f.two_point_overlap_all _ _ hD))
  dsimp only at h ⊢
  have hn : (2 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d + 2 by omega)
  have hp : 0 < ((d + 2 : ℕ) : ℝ) / (((d + 2 : ℕ) : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  rw [integral_on_support_eq f _ hp] at h
  exact h

end Kakeya.Ninety153
