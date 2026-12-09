module

public import Kakeya.Ninety153Volume

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace Kakeya.Ninety153

open Kakeya.Conditional Kakeya.Eighty4 Kakeya.Ninety21 Kakeya.Ninety109 Kakeya.Ninety152

/-- The unit axial interval needs this many segments of length at most `ρ`. -/
noncomputable def subdivisionCount (ρ : ℝ) : ℕ := ⌈1 / ρ⌉₊

noncomputable def subdivisionMidpoint (ρ : ℝ) (i : Fin (subdivisionCount ρ)) : ℝ :=
  -(1 / 2) + ((i.val : ℝ) + 1 / 2) * ρ

private theorem exists_subdivisionMidpoint {a ρ : ℝ} (hρ : 0 < ρ) (ha : |a| ≤ 1 / 2) :
    ∃ i : Fin (subdivisionCount ρ), |a - subdivisionMidpoint ρ i| ≤ ρ / 2 := by
  let x := (a + 1 / 2) / ρ
  let k := ⌈x⌉₊ - 1
  have hx₀ : 0 ≤ x := div_nonneg (by linarith [(abs_le.mp ha).1]) hρ.le
  have hx₁ : x ≤ 1 / ρ :=
    div_le_div_of_nonneg_right (by linarith [(abs_le.mp ha).2]) hρ.le
  have hcount : 0 < subdivisionCount ρ := Nat.ceil_pos.mpr (by positivity)
  have hceil : ⌈x⌉₊ ≤ subdivisionCount ρ := Nat.ceil_mono hx₁
  have hk : k < subdivisionCount ρ := by dsimp [k]; omega
  have hlow : (k : ℝ) ≤ x := by
    by_cases h : k = 0
    · simpa only [h, Nat.cast_zero] using hx₀
    · exact (Nat.lt_ceil.mp (show k < ⌈x⌉₊ by dsimp [k] at h ⊢; omega)).le
  have hhigh : x ≤ (k : ℝ) + 1 := by
    refine (Nat.le_ceil x).trans ?_
    exact_mod_cast (show ⌈x⌉₊ ≤ k + 1 by dsimp [k]; omega)
  refine ⟨⟨k, hk⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := (le_div_iff₀ hρ).mp hlow
    dsimp [subdivisionMidpoint]
    nlinarith
  · have h := (div_le_iff₀ hρ).mp hhigh
    dsimp [subdivisionMidpoint]
    nlinarith

variable {T : Type*} [Fintype T] {d : ℕ} {A : ℝ≥0} (f : TubeFamily T d A)

/-- Clip a tube to a fixed axial interval. Adjacent segments share their
boundary, and intersecting with the original tube clips the last segment. -/
def subdivisionSegment (ρ : ℝ) (i : T × Fin (subdivisionCount ρ)) : Set (Space (d + 2)) :=
  f.tube i.1 ∩ {x | |inner ℝ (x - f.center i.1) (f.direction i.1) -
    subdivisionMidpoint ρ i.2| ≤ ρ / 2}

private theorem tube_axial_coordinate (t : T) (a : ℝ) (w : Space (d + 2))
    (hw : inner ℝ w (f.direction t) = 0) :
    inner ℝ (f.center t + a • f.direction t + w - f.center t) (f.direction t) = a := by
  rw [show f.center t + a • f.direction t + w - f.center t = a • f.direction t + w by abel,
    inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, f.unit, hw]
  ring

theorem exists_subdivisionSegment {ρ : ℝ} (hρ : 0 < ρ) (t : T)
    {x : Space (d + 2)} (hx : x ∈ f.tube t) :
    ∃ i : Fin (subdivisionCount ρ), x ∈ subdivisionSegment f ρ (t, i) := by
  obtain ⟨a, w, ha, hw, hδ, rfl⟩ := hx
  obtain ⟨i, hi⟩ := exists_subdivisionMidpoint hρ ha
  refine ⟨i, ⟨⟨a, w, ha, hw, hδ, rfl⟩, ?_⟩⟩
  change |inner ℝ (f.center t + a • f.direction t + w - f.center t) (f.direction t) -
    subdivisionMidpoint ρ i| ≤ ρ / 2
  rwa [tube_axial_coordinate f t a w hw]

theorem subdivisionSegment_measurable (ρ : ℝ) (i : T × Fin (subdivisionCount ρ)) :
    MeasurableSet (subdivisionSegment f ρ i) := by
  classical
  apply (f.measurable i.1).inter
  have h : Continuous (fun x : Space (d + 2) =>
      |inner ℝ (x - f.center i.1) (f.direction i.1) - subdivisionMidpoint ρ i.2|) :=
    continuous_abs.comp (((continuous_id.sub continuous_const).inner continuous_const).sub
      continuous_const)
  exact (isClosed_le h continuous_const).measurableSet

noncomputable def subdivisionVolume (ρ : ℝ) : ℝ :=
  (2 * tripleRadiusTransverseCoefficient d) * (ρ / 2 + f.δ) * f.δ ^ (d + 1)

theorem subdivisionSegment_mass_le (μ : Measure (Space (d + 2))) [IsFiniteMeasure μ]
    (hμ : μ ≤ volume) {ρ : ℝ} (hρ : 0 < ρ) (i : T × Fin (subdivisionCount ρ)) :
    mass μ (subdivisionSegment f ρ i) ≤ subdivisionVolume f ρ := by
  classical
  let b := f.center i.1 + subdivisionMidpoint ρ i.2 • f.direction i.1
  let r := ρ / 2 + f.δ
  have hsub : subdivisionSegment f ρ i ⊆ f.tube i.1 ∩ Metric.closedBall b r := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    obtain ⟨a, w, _, hw, hδ, rfl⟩ := hx.1
    have hax := hx.2
    change |inner ℝ (f.center i.1 + a • f.direction i.1 + w - f.center i.1)
      (f.direction i.1) - subdivisionMidpoint ρ i.2| ≤ ρ / 2 at hax
    rw [tube_axial_coordinate f i.1 a w hw] at hax
    rw [Metric.mem_closedBall, dist_eq_norm,
      show f.center i.1 + a • f.direction i.1 + w - b =
        (a - subdivisionMidpoint ρ i.2) • f.direction i.1 + w by
          dsimp [b]
          rw [sub_smul]
          abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, f.unit, mul_one, Real.norm_eq_abs]
    exact add_le_add hax hδ
  have hr : 0 ≤ r := by dsimp [r]; linarith [f.positive]
  refine le_trans ?_ (tube_ball_mass_le f μ hμ i.1 b r hr)
  rw [conditional_mass_eq_measure_toReal μ _ (subdivisionSegment_measurable f ρ i),
    conditional_mass_eq_measure_toReal μ _ ((f.measurable i.1).inter measurableSet_closedBall)]
  exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)

/-- Assign whole exact pieces to subdivision labels. Occupancy is indexed by
the parent tube and the axial interval, with one label for their occupied pair. -/
noncomputable def cylinderLevel_of_subdivision [DecidableEq T]
    (μ : Measure (Space (d + 2))) [IsFiniteMeasure μ] (hμ : μ ≤ volume)
    (m : DyadicIndex (Fintype.card T)) (ρ : ℝ) (hρ : 0 < ρ)
    (label : Finset T → T × Fin (subdivisionCount ρ))
    (hCover : ∀ S : Finset T, (concreteDyadicBand f.tube m ∩ exactPiece f.tube S).Nonempty →
      concreteDyadicBand f.tube m ∩ exactPiece f.tube S ⊆ subdivisionSegment f ρ (label S)) :
    CylinderLevel (B := T × Fin (subdivisionCount ρ)) μ f.tube m (subdivisionVolume f ρ) :=
  CylinderLevel.of_assignment label (subdivisionSegment f ρ) 0 hCover
    (fun S _ => subdivisionSegment_measurable f ρ (label S))
    (fun S _ => subdivisionSegment_mass_le f μ hμ hρ (label S))

/-- Subdivision bounds the occupied count by the total number of parent
segments over all tubes. -/
theorem occupied_card_le_of_subdivision [DecidableEq T]
    {μ : Measure (Space (d + 2))} {m V ρ}
    (s : CylinderLevel (B := T × Fin (subdivisionCount ρ)) μ f.tube m V) :
    s.occupied.card ≤ Fintype.card T * subdivisionCount ρ := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ s.occupied

/-- Multiplying the segment count by the volume bound and applying direction
packing bounds the band mass. At a fixed multiplicity, the coefficient is
uniform in the number of tubes when the segment length is fixed. -/
theorem band_mass_le_of_subdivision [DecidableEq T]
    {μ : Measure (Space (d + 2))} [IsFiniteMeasure μ] {m ρ}
    (s : CylinderLevel (B := T × Fin (subdivisionCount ρ)) μ f.tube m (subdivisionVolume f ρ))
    (hρ : 0 < ρ) :
    mass μ (concreteDyadicBand f.tube m) ≤
      (2 * tripleRadiusTransverseCoefficient d) * (subdivisionCount ρ : ℝ) *
        (ρ / 2 + f.δ) * (A : ℝ) ^ (d + 1) := by
  have hδ := f.positive
  have hcoef : 0 ≤ tripleRadiusTransverseCoefficient d := ENNReal.toReal_nonneg
  have hV : 0 ≤ subdivisionVolume f ρ := by unfold subdivisionVolume; positivity
  have hCount : (s.occupied.card : ℝ) ≤
      (Fintype.card T : ℝ) * (subdivisionCount ρ : ℝ) := by
    exact_mod_cast occupied_card_le_of_subdivision f s
  calc
    _ ≤ ((Fintype.card T : ℝ) * (subdivisionCount ρ : ℝ)) * subdivisionVolume f ρ :=
      (s.mass_bound f.measurable).trans (mul_le_mul_of_nonneg_right hCount hV)
    _ = (2 * tripleRadiusTransverseCoefficient d) * (subdivisionCount ρ : ℝ) *
        (ρ / 2 + f.δ) * ((Fintype.card T : ℝ) * f.δ ^ (d + 1)) := by
      unfold subdivisionVolume
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f.normalization (by positivity)

end Kakeya.Ninety153
