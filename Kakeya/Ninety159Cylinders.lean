module

public import Kakeya.Ninety153Endpoint

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace Kakeya.Ninety159

open Kakeya.Conditional Kakeya.Eighty4 Kakeya.Ninety21 Kakeya.Ninety109 Kakeya.Ninety152
open Kakeya.Ninety153 (cylinderRadius cylinderRadius_pos exact_piece_localized)
open Kakeya.TubeBall

/-- The cylinder around the projection of `x` onto the tube axis has axial
length `2 * r` and transverse radius `δ`. -/
def projectedCylinder {n : ℕ} (p v x : Space n) (δ r : ℝ) : Set (Space n) :=
  let e := directionCoordinates p v
  e ⁻¹' (Metric.closedBall (e x).1 r ×ˢ Metric.closedBall 0 δ)

theorem projectedCylinder_measurable {n : ℕ} (p v x : Space n) (δ r : ℝ) :
    MeasurableSet (projectedCylinder p v x δ r) :=
  (measurableSet_closedBall.prod measurableSet_closedBall).preimage
    (directionCoordinates p v).measurable

theorem tube_ball_subset_projectedCylinder {n : ℕ} (p v x : Space n) (δ r : ℝ) :
    unitTube p v δ ∩ Metric.closedBall x r ⊆ projectedCylinder p v x δ r :=
  fun y hy => ⟨directionCoordinates_axis_ball p v x y r hy.2,
    unitTube_transverse_coordinate_bound p v δ hy.1⟩

theorem projectedCylinder_mass_le {d : ℕ} (μ : Measure (Space (d + 2))) [IsFiniteMeasure μ]
    (hμ : μ ≤ volume) (p v x : Space (d + 2)) {δ r : ℝ}
    (hv : v ≠ 0) (hδ : 0 ≤ δ) (hr : 0 ≤ r) :
    mass μ (projectedCylinder p v x δ r) ≤
      (2 * tripleRadiusTransverseCoefficient d) * r * δ ^ (d + 1) := by
  have h := (hμ (projectedCylinder p v x δ r)).trans
    ((directionCoordinates_measurePreserving p v).measure_preimage_le
      (Metric.closedBall ((directionCoordinates p v) x).1 r ×ˢ Metric.closedBall 0 δ))
  rw [Measure.volume_eq_prod, Measure.prod_prod, directionLine_closedBall_volume p v x r hv hr,
    transverse_closedBall_volume v δ hv] at h
  have hReal := ENNReal.toReal_mono (by finiteness) h
  rw [conditional_mass_eq_measure_toReal μ _ (projectedCylinder_measurable p v x δ r)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show 0 ≤ 2 * r by positivity), ENNReal.toReal_ofReal hδ] at hReal
  exact hReal.trans_eq (by unfold tripleRadiusTransverseCoefficient; ring)

/-- The factor of two converts the localization radius into an axial length. -/
noncomputable abbrev axialLengthConstant (d : ℕ) (A : ℝ≥0) : ℝ≥0 :=
  2 * Ninety153.radiusConstant d A

theorem axialLengthConstant_pos (d : ℕ) (A : ℝ≥0) : 0 < axialLengthConstant d A :=
  mul_pos (by norm_num) Ninety153.radiusConstant_pos

variable {T : Type*} [Fintype T] {d : ℕ} {A : ℝ≥0}

noncomputable abbrev axialLength (m : DyadicIndex (Fintype.card T)) : ℝ :=
  cylinderRadius (axialLengthConstant d A) (dyadicScale (Fintype.card T) m) (d + 1)

theorem axialLength_half (m : DyadicIndex (Fintype.card T)) :
    axialLength (d := d) (A := A) m / 2 =
      cylinderRadius (Ninety153.radiusConstant d A) (dyadicScale (Fintype.card T) m) (d + 1) := by
  unfold axialLength cylinderRadius axialLengthConstant
  push_cast
  ring

variable [DecidableEq T] (f : TubeFamily T d A)

noncomputable abbrev cylinderVolume (m : DyadicIndex (Fintype.card T)) : ℝ :=
  tripleRadiusTransverseCoefficient d * axialLength (d := d) (A := A) m * f.δ ^ (d + 1)

/-- A whole exact piece lies in a cylinder of the prescribed axial length,
whose parent tube contains the exact piece. -/
theorem exact_piece_subset_projectedCylinder (m : DyadicIndex (Fintype.card T))
    (S : Finset T) {x : Space (d + 2)}
    (hx : x ∈ concreteDyadicBand f.tube m ∩ exactPiece f.tube S) :
    ∃ t : T, concreteDyadicBand f.tube m ∩ exactPiece f.tube S ⊆
      f.tube t ∩ projectedCylinder (f.center t) (f.direction t) x f.δ
        (axialLength (d := d) (A := A) m / 2) := by
  have hConst : (Ninety153.pairConstant d A : ℝ) ≤ (Ninety153.radiusConstant d A : ℝ) ^ (d + 1) := by
    have hOne : (1 : ℝ) ≤ (Ninety153.radiusConstant d A : ℝ) := by
      change (1 : ℝ) ≤ ↑((1 : ℝ≥0) + Ninety153.pairConstant d A)
      simp
    refine le_trans ?_ (le_self_pow₀ hOne (Nat.succ_ne_zero d))
    change (Ninety153.pairConstant d A : ℝ) ≤ ↑((1 : ℝ≥0) + Ninety153.pairConstant d A)
    simp
  obtain ⟨t, ht⟩ := exact_piece_localized f m (Ninety153.radiusConstant d A)
    (by exact_mod_cast Ninety153.radiusConstant_pos (d := d) (A := A))
    (fun y z hD _ => (f.two_point_overlap_all y z hD).trans
      (div_le_div_of_nonneg_right hConst (by positivity))) S hx
  rw [axialLength_half]
  exact ⟨t, fun y hy => ⟨(ht hy).1, tube_ball_subset_projectedCylinder _ _ _ _ _ (ht hy)⟩⟩

/-- The cover records which cylinder each exact piece is assigned to. Every
occupied cylinder has a representative in one of its assigned pieces. -/
structure CylinderCover (m : DyadicIndex (Fintype.card T)) (B : Type*) where
  occupied : Finset B
  parent : B → T
  center : B → Space (d + 2)
  point : B → Space (d + 2)
  label : Finset T → B
  assign : ∀ S : Finset T, (concreteDyadicBand f.tube m ∩ exactPiece f.tube S).Nonempty →
    label S ∈ occupied ∧ concreteDyadicBand f.tube m ∩ exactPiece f.tube S ⊆
      f.tube (parent (label S)) ∩
        projectedCylinder (f.center (parent (label S))) (f.direction (parent (label S)))
          (center (label S)) f.δ (axialLength (d := d) (A := A) m / 2)
  point_assigned : ∀ i ∈ occupied, ∃ S : Finset T, label S = i ∧
    point i ∈ concreteDyadicBand f.tube m ∩ exactPiece f.tube S

/-- Separate labels for the nonempty exact pieces give one cylinder cover. -/
noncomputable def cylinderCover [Nonempty T] (m : DyadicIndex (Fintype.card T)) :
    CylinderCover f m (Fin (Fintype.card (Finset T))) := by
  classical
  let piece (S : Finset T) := concreteDyadicBand f.tube m ∩ exactPiece f.tube S
  let label := Fintype.equivFin (Finset T)
  let occupied := (Finset.univ.filter fun S => (piece S).Nonempty).image label
  let point (i : Fin (Fintype.card (Finset T))) : Space (d + 2) :=
    if h : (piece (label.symm i)).Nonempty then h.choose else 0
  have hPoint (S : Finset T) (hS : (piece S).Nonempty) : point (label S) ∈ piece S := by
    simpa only [point, Equiv.symm_apply_apply, dite_eq_left hS] using hS.choose_spec
  let parent (i : Fin (Fintype.card (Finset T))) : T :=
    if hi : point i ∈ piece (label.symm i) then
      (exact_piece_subset_projectedCylinder f m _ hi).choose
    else Classical.choice inferInstance
  refine ⟨occupied, parent, point, point, label, ?_, ?_⟩
  · intro S hS
    refine ⟨Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩, ?_⟩
    simpa only [parent, Equiv.symm_apply_apply, dite_eq_left (hPoint S hS)] using
      (exact_piece_subset_projectedCylinder f m S (hPoint S hS)).choose_spec
  · intro i hi
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨S, rfl, hPoint S (Finset.mem_filter.mp hS).2⟩

/-- Use the cylinder cover with the existing incidence and dyadic summation lemmas. -/
noncomputable def CylinderCover.toCylinderLevel {m : DyadicIndex (Fintype.card T)} {B : Type*}
    (cover : CylinderCover f m B) :
    CylinderLevel (B := B) f.supportVolume f.tube m (cylinderVolume f m) := by
  let cyl (i : B) := f.tube (cover.parent i) ∩
    projectedCylinder (f.center (cover.parent i)) (f.direction (cover.parent i))
      (cover.center i) f.δ (axialLength (d := d) (A := A) m / 2)
  refine ⟨cover.occupied, cyl, cover.point, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨S, _, hx⟩ := cover.point_assigned i hi
    exact hx.1
  · intro i hi
    obtain ⟨S, rfl, hx⟩ := cover.point_assigned i hi
    exact (cover.assign S ⟨_, hx⟩).2 hx
  · intro S hS
    exact ⟨cover.label S, (cover.assign S hS).1, (cover.assign S hS).2⟩
  · intro i _
    exact (f.measurable _).inter (projectedCylinder_measurable _ _ _ _ _)
  · intro i _
    have hr : 0 < axialLength (d := d) (A := A) m :=
      cylinderRadius_pos (d + 1) (by exact_mod_cast axialLengthConstant_pos d A)
        (dyadicScale_pos _ m)
    have hv : f.direction (cover.parent i) ≠ 0 := fun he => by
      simpa [he] using f.unit (cover.parent i)
    have h := projectedCylinder_mass_le f.supportVolume f.supportVolume_le
      (f.center (cover.parent i)) (f.direction (cover.parent i)) (cover.center i)
      hv f.positive.le (show 0 ≤ axialLength (d := d) (A := A) m / 2 by positivity)
    refine le_trans ?_ (h.trans_eq (by unfold cylinderVolume; ring))
    rw [conditional_mass_eq_measure_toReal f.supportVolume _
      ((f.measurable _).inter (projectedCylinder_measurable _ _ _ _ _)),
      conditional_mass_eq_measure_toReal f.supportVolume _ (projectedCylinder_measurable _ _ _ _ _)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)

end Kakeya.Ninety159
