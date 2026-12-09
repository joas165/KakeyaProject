module

public import Kakeya.Ninety152Cylinders
public import Kakeya.Ninety109TubeFamily

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace Kakeya.Ninety153

open Kakeya.Conditional Kakeya.Eighty4 Kakeya.Ninety21 Kakeya.Ninety109

/-- Multiply the uniform tube-volume bound by the direction-packing budget. -/
theorem tube_mass_sum_le {X T : Type*} [MeasurableSpace X] [Fintype T]
    (μ : Measure X) (tubes : T → Set X) (d : ℕ) (δ C K : ℝ) (hC : 0 ≤ C)
    (hTube : ∀ t, mass μ (tubes t) ≤ C * δ ^ d)
    (hPacking : (Fintype.card T : ℝ) * δ ^ d ≤ K) :
    (∑ t, mass μ (tubes t)) ≤ C * K := by
  calc
    _ ≤ ∑ _t : T, C * δ ^ d := Finset.sum_le_sum fun t _ => hTube t
    _ = C * ((Fintype.card T : ℝ) * δ ^ d) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPacking hC

/-- Manuscript radius at a multiplicity level, with `d` transverse dimensions. -/
noncomputable def cylinderRadius (R q : ℝ) (d : ℕ) : ℝ :=
  R / q ^ ((1 : ℝ) / (d : ℝ))

theorem cylinderRadius_pos (d : ℕ) {R q : ℝ} (hR : 0 < R) (hq : 0 < q) :
    0 < cylinderRadius R q d :=
  div_pos hR (Real.rpow_pos_of_pos hq _)

theorem cylinderRadius_pow (d : ℕ) (R : ℝ) {q : ℝ} (hq : 0 < q) (hd : 0 < d) :
    cylinderRadius R q d ^ d = R ^ d / q := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold cylinderRadius
  rw [div_pow, ← Real.rpow_mul_natCast hq.le,
    div_mul_cancel₀ _ hdR, Real.rpow_one]

/-- The radius cancels the multiplicity weight, leaving the same direction-packing
budget as at the unit level. -/
theorem normalized_cylinder_volume (d : ℕ) {q : ℝ} (hq : 0 < q)
    (N δ R C K : ℝ) (hCR : 0 ≤ C * R)
    (hPacking : N * δ ^ (d + 1) ≤ K) :
    q ^ ((1 : ℝ) / (((d + 2 : ℕ) : ℝ) - 1)) * N *
        (C * cylinderRadius R q (d + 1) * δ ^ (d + 1)) ≤ C * R * K := by
  have he : (((d + 2 : ℕ) : ℝ) - 1) = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [he]
  unfold cylinderRadius
  convert mul_le_mul_of_nonneg_left hPacking hCR using 1
  field_simp [(Real.rpow_pos_of_pos hq ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))).ne']

section Concrete

variable {T : Type*} [Fintype T] {d : ℕ} {A : ℝ≥0}
    (f : TubeFamily T d A) (μ : Measure (Space (d + 2))) [IsFiniteMeasure μ]

/-- Localizing a tube to a ball gives the cylinder-volume bound for any finite
measure below Euclidean volume. -/
theorem tube_ball_mass_le (hμ : μ ≤ volume) (t : T) (x : Space (d + 2))
    (r : ℝ) (hr : 0 ≤ r) :
    mass μ (f.tube t ∩ Metric.closedBall x r) ≤
      (2 * tripleRadiusTransverseCoefficient d) * r * f.δ ^ (d + 1) := by
  classical
  have h := TubeBall.unitTube_ball_volume_le_explicit_arbitrary_direction d
    (f.center t) (f.direction t) x f.δ r (fun he => by simpa [he] using f.unit t) hr
  have hReal := ENNReal.toReal_mono (by finiteness)
    ((hμ (f.tube t ∩ Metric.closedBall x r)).trans h)
  rw [conditional_mass_eq_measure_toReal μ _
    ((f.measurable t).inter measurableSet_closedBall)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show 0 ≤ 2 * r by positivity),
    ENNReal.toReal_ofReal f.positive.le] at hReal
  exact hReal.trans_eq (by unfold tripleRadiusTransverseCoefficient; ring)

/-- A unit tube has mass at most a dimensional constant times `δ^(d + 1)`. -/
theorem tube_mass_le (hμ : μ ≤ volume) (hδ : f.δ ≤ 1) (t : T) :
    mass μ (f.tube t) ≤ 3 * tripleRadiusTransverseCoefficient d * f.δ ^ (d + 1) := by
  classical
  have hs : f.tube t ⊆ Metric.closedBall (f.center t) (3 / 2) := by
    rintro _ ⟨a, w, ha, _, hw, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm,
      show f.center t + a • f.direction t + w - f.center t = a • f.direction t + w by abel]
    have h := norm_add_le (a • f.direction t) w
    rw [norm_smul, f.unit, mul_one, Real.norm_eq_abs] at h
    linarith
  have h := tube_ball_mass_le f μ hμ t (f.center t) (3 / 2) (by norm_num)
  rw [Set.inter_eq_left.mpr hs] at h
  exact h.trans_eq (by ring)

theorem tube_family_mass_sum_le (hμ : μ ≤ volume) (hδ : f.δ ≤ 1) :
    (∑ t, mass μ (f.tube t)) ≤
      3 * tripleRadiusTransverseCoefficient d * (A : ℝ) ^ (d + 1) := by
  classical
  exact tube_mass_sum_le μ f.tube (d + 1) f.δ _ _
    (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (tube_mass_le f μ hμ hδ) f.normalization

/-- A bound for the common incidences of two points yields the ball localization
of each exact piece of the manuscript's multiplicity band. -/
theorem exact_piece_localized [DecidableEq T] (m : DyadicIndex (Fintype.card T))
    (R : ℝ) (hR : 0 < R)
    (hPair : ∀ x y : Space (d + 2), 0 < dist x y →
      (membershipPattern f.tube x ∩ membershipPattern f.tube y).Nonempty →
      ((membershipPattern f.tube x ∩ membershipPattern f.tube y).card : ℝ) ≤
        R ^ (d + 1) / dist x y ^ (d + 1))
    (S : Finset T) {x : Space (d + 2)}
    (hx : x ∈ concreteDyadicBand f.tube m ∩ exactPiece f.tube S) :
    ∃ t : T, concreteDyadicBand f.tube m ∩ exactPiece f.tube S ⊆
      f.tube t ∩
        Metric.closedBall x (cylinderRadius R (dyadicScale (Fintype.card T) m) (d + 1)) := by
  let q := dyadicScale (Fintype.card T) m
  have hq : 0 < q := dyadicScale_pos _ _
  have hS : membershipPattern f.tube x = S := hx.2
  have hqS : q ≤ (S.card : ℝ) := by
    have h := hx.1.1
    rw [tubeMultiplicity_eq_count] at h
    change q ≤ ((membershipPattern f.tube x).card : ℝ) at h
    rwa [hS] at h
  have hne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hq.trans_le hqS)
  obtain ⟨t, ht⟩ := hne
  refine ⟨t, fun y hy => ⟨exactPiece_subset_common f.tube S hy.2 t ht, ?_⟩⟩
  apply Metric.mem_closedBall.mpr
  have hr := cylinderRadius_pos (d + 1) hR hq
  by_cases hxy : y = x
  · simpa [hxy] using hr.le
  have hdist : 0 < dist y x := dist_pos.mpr hxy
  have hyS : membershipPattern f.tube y = S := hy.2
  have h := hPair y x hdist (by rw [hyS, hS, Finset.inter_self]; exact ⟨t, ht⟩)
  rw [hyS, hS, Finset.inter_self] at h
  apply le_of_pow_le_pow_left₀ (n := d + 1) (by omega) hr.le
  rw [cylinderRadius_pow (d + 1) R hq (by omega), le_div_iff₀ hq, mul_comm]
  exact (le_div_iff₀ (pow_pos hdist _)).mp (hqS.trans h)

/-- Give each nonempty exact piece a label and localize it inside one of its
original tubes. The localized sets have the manuscript's cylinder volume bound. -/
noncomputable def cylinderLevel_of_pair_overlap [DecidableEq T] (hμ : μ ≤ volume)
    (m : DyadicIndex (Fintype.card T)) (R : ℝ) (hR : 0 < R)
    (hPair : ∀ x y : Space (d + 2), 0 < dist x y →
      (membershipPattern f.tube x ∩ membershipPattern f.tube y).Nonempty →
      ((membershipPattern f.tube x ∩ membershipPattern f.tube y).card : ℝ) ≤
        R ^ (d + 1) / dist x y ^ (d + 1)) :
    Kakeya.Ninety152.CylinderLevel
      (B := Fin (Fintype.card (Finset T))) μ f.tube m
      ((2 * tripleRadiusTransverseCoefficient d) *
        cylinderRadius R (dyadicScale (Fintype.card T) m) (d + 1) * f.δ ^ (d + 1)) := by
  classical
  let r := cylinderRadius R (dyadicScale (Fintype.card T) m) (d + 1)
  let E (S : Finset T) := concreteDyadicBand f.tube m ∩ exactPiece f.tube S
  let label := Fintype.equivFin (Finset T)
  have hCover (S : Finset T) (hS : (E S).Nonempty) :
      ∃ (t : T) (x : Space (d + 2)), E S ⊆ f.tube t ∩ Metric.closedBall x r := by
    obtain ⟨x, hx⟩ := hS
    obtain ⟨t, ht⟩ := exact_piece_localized f m R hR hPair S hx
    exact ⟨t, x, ht⟩
  let cylinder (i : Fin (Fintype.card (Finset T))) : Set (Space (d + 2)) :=
    if hS : (E (label.symm i)).Nonempty then
      f.tube ((hCover (label.symm i) hS).choose) ∩
        Metric.closedBall ((hCover (label.symm i) hS).choose_spec.choose) r
    else ∅
  have hCylinder (S : Finset T) (hS : (E S).Nonempty) :
      cylinder (label S) = f.tube ((hCover S hS).choose) ∩
        Metric.closedBall ((hCover S hS).choose_spec.choose) r := by
    simp only [cylinder, Equiv.symm_apply_apply, dite_eq_left hS]
  refine Kakeya.Ninety152.CylinderLevel.of_assignment label cylinder 0 ?_ ?_ ?_
  · intro S hS
    rw [hCylinder S hS]
    exact (hCover S hS).choose_spec.choose_spec
  · intro S hS
    rw [hCylinder S hS]
    exact (f.measurable _).inter measurableSet_closedBall
  · intro S hS
    rw [hCylinder S hS]
    exact tube_ball_mass_le f μ hμ _ _ r
      (cylinderRadius_pos (d + 1) hR (dyadicScale_pos _ _)).le

end Concrete

end Kakeya.Ninety153
