module

public import Kakeya.Ninety153Shells

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace Kakeya.Ninety159

open Kakeya.Conditional Kakeya.Eighty4 Kakeya.Ninety109 Kakeya.Ninety152
open Kakeya.Ninety153 (cylinderRadius)

noncomputable def shortCutoff (δ σ q : ℝ) (d : ℕ) (C : ℝ) : ℝ :=
  min (cylinderRadius σ q d) (C * δ * q ^ (1 / (d : ℝ)))

/-- Later labels in the interval between the short and long shells, restricted
to distances at least `δ` by global representative separation. -/
noncomputable def middleNeighbors {X B : Type*} [MetricSpace X] [LinearOrder B]
    (R : Finset B) (x : B → X) (i : B) (δ b ρ : ℝ) : Finset B := by
  classical
  exact R.filter fun j => i < j ∧ max δ b ≤ dist (x i) (x j) ∧ dist (x i) (x j) < ρ

/-- The 159 shell hypotheses on one set of representatives. The middle
interval is outside the shells in Steps 8 and 9 and needs its own budget. -/
structure SeparatedCylinderShells {d : ℕ} {T B : Type*}
    [Fintype T] [DecidableEq T] [LinearOrder B]
    {μ : Measure (Kakeya.Space (d + 1))} {tubes : T → Set (Kakeya.Space (d + 1))}
    {m V} (s : CylinderLevel (B := B) μ tubes m V)
    (δ σ C c residualConstant : ℝ) : Prop where
  global_sep : ∀ i ∈ s.occupied, ∀ j ∈ s.occupied, i ≠ j →
    δ ≤ dist (s.point i) (s.point j)
  short_sep :
    let b := shortCutoff δ σ (dyadicScale (Fintype.card T) m) d C
    ∀ i ∈ s.occupied, ∀ h : ℕ,
      let r := (2 : ℝ) ^ h * δ
      let J := Ninety153.shellNeighbors s.occupied (membershipPattern tubes ∘ s.point) s.point i r
        (min (2 * r) b)
      ∀ j ∈ J, ∀ l ∈ J, j ≠ l → c * r ≤ dist (s.point j) (s.point l)
  long_sep :
    let ρ := cylinderRadius σ (dyadicScale (Fintype.card T) m) d
    ∀ i ∈ s.occupied, ∀ h : ℕ,
      let r := (2 : ℝ) ^ h * ρ
      let J := Ninety153.shellNeighbors s.occupied (membershipPattern tubes ∘ s.point) s.point i r
        (2 * r)
      ∀ j ∈ J, ∀ l ∈ J, j ≠ l → c * r ≤ dist (s.point j) (s.point l)
  middle :
    let q := dyadicScale (Fintype.card T) m
    let ρ := cylinderRadius σ q d
    let b := shortCutoff δ σ q d C
    (∑ i ∈ s.occupied, ∑ j ∈ middleNeighbors s.occupied s.point i δ b ρ,
      ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ)) ≤
      residualConstant * ((m.val + 1 : ℕ) : ℝ) * (q * s.occupied.card)

/-- Separation in every contributing shell on either side of the axial length.
The short shells include the ones beyond the cutoff `b`. -/
structure CylinderShellSeparation {d : ℕ} {T B : Type*}
    [Fintype T] [DecidableEq T] [LinearOrder B]
    {μ : Measure (Kakeya.Space (d + 1))} {tubes : T → Set (Kakeya.Space (d + 1))}
    {m V} (s : CylinderLevel (B := B) μ tubes m V) (δ σ c : ℝ) : Prop where
  global_sep : ∀ i ∈ s.occupied, ∀ j ∈ s.occupied, i ≠ j →
    δ ≤ dist (s.point i) (s.point j)
  short_sep :
    let ρ := cylinderRadius σ (dyadicScale (Fintype.card T) m) d
    ∀ i ∈ s.occupied, ∀ h : ℕ,
      let r := (2 : ℝ) ^ h * δ
      let J := Ninety153.shellNeighbors s.occupied (membershipPattern tubes ∘ s.point) s.point i r
        (min (2 * r) ρ)
      ∀ j ∈ J, ∀ l ∈ J, j ≠ l → c * r ≤ dist (s.point j) (s.point l)
  long_sep :
    let ρ := cylinderRadius σ (dyadicScale (Fintype.card T) m) d
    ∀ i ∈ s.occupied, ∀ h : ℕ,
      let r := (2 : ℝ) ^ h * ρ
      let J := Ninety153.shellNeighbors s.occupied (membershipPattern tubes ∘ s.point) s.point i r
        (2 * r)
      ∀ j ∈ J, ∀ l ∈ J, j ≠ l → c * r ≤ dist (s.point j) (s.point l)

noncomputable abbrev shellOverlapConstant (d extra : ℕ)
    (σ c pairConstant residualConstant : ℝ≥0) : ℝ≥0 :=
  Ninety153.shellOverlapConstantAtCutoff d extra σ c pairConstant residualConstant

theorem residualNeighbors_eq_middleNeighbors {X B : Type*}
    [MetricSpace X] [LinearOrder B] {R : Finset B} {x : B → X} {i : B} (hi : i ∈ R)
    {δ b ρ : ℝ} (hSep : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → δ ≤ dist (x i) (x j)) :
    Ninety153.residualNeighbors R x i δ b ρ = middleNeighbors R x i δ b ρ := by
  classical
  ext j
  simp only [Ninety153.residualNeighbors, middleNeighbors, Finset.mem_filter]
  constructor
  · rintro ⟨hj, hij, hDistance⟩
    have hδ := hSep i hi j hj hij.ne
    rcases hDistance with hBelow | ⟨hAbove, hlt⟩
    · exact (not_lt_of_ge (le_trans (min_le_left δ ρ) hδ) hBelow).elim
    · exact ⟨hj, hij, max_le hδ hAbove, hlt⟩
  · rintro ⟨hj, hij, hlo, hhi⟩
    exact ⟨hj, hij, Or.inr ⟨(le_max_right δ b).trans hlo, hhi⟩⟩

theorem shortCutoff_le_dyadic {δ σ q C : ℝ} {d extra : ℕ} (hd : 1 ≤ d)
    (hδ : 0 < δ) (hq : 1 ≤ q) (hC : 1 ≤ C) (hC_le : C ≤ (2 : ℝ) ^ extra) :
    shortCutoff δ σ q d C ≤ δ * ((2 : ℝ) ^ extra * q) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hqPower : q ^ (1 / (d : ℝ)) ≤ q :=
    Real.rpow_le_self_of_one_le hq ((div_le_iff₀ (by linarith)).2 (by linarith))
  calc
    shortCutoff δ σ q d C ≤ C * δ * q ^ (1 / (d : ℝ)) := min_le_right _ _
    _ ≤ C * δ * q := mul_le_mul_of_nonneg_left hqPower (mul_nonneg (by linarith) hδ.le)
    _ ≤ (2 : ℝ) ^ extra * δ * q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hδ.le) (by linarith)
    _ = _ := by ring

/-- Steps 8–9 with the 159 cutoff give the ordered overlap bound at the
level scale `m.val + 1 = log₂(2q)`. -/
theorem overlap_of_manuscript_shells
    {d : ℕ} {T B : Type*} [Fintype T] [DecidableEq T] [LinearOrder B]
    {μ : Measure (Kakeya.Space (d + 1))} {tubes : T → Set (Kakeya.Space (d + 1))}
    {m V} (s : CylinderLevel (B := B) μ tubes m V)
    (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ)
    (σ : ℝ≥0) (C : ℝ) (c D₀ C₀ : ℝ≥0) (hσ : 0 < σ) (hc : 0 < c)
    (extra : ℕ) (hC : 1 ≤ C) (hC_le : C ≤ (2 : ℝ) ^ extra)
    (shells : SeparatedCylinderShells s δ σ C c C₀)
    (hPair : ∀ i ∈ s.occupied, ∀ j ∈ s.occupied, 0 < dist (s.point i) (s.point j) →
      ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ) ≤
        (D₀ : ℝ) / dist (s.point i) (s.point j) ^ d) :
    GlobalOrderedOverlapBound
      (shellOverlapConstant d extra σ c D₀ C₀ * (m.val + 1 : ℕ) : ℝ≥0)
      s.occupied (membershipPattern tubes ∘ s.point) := by
  let q := dyadicScale (Fintype.card T) m
  let ρ := cylinderRadius σ q d
  let b := shortCutoff δ σ q d C
  have hq : 1 ≤ q := one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ))
  have hb : b ≤ δ * ((2 : ℝ) ^ extra * q) := shortCutoff_le_dyadic hd hδ hq hC hC_le
  apply Ninety153.overlap_of_shells_at_cutoff s hd δ hδ σ c D₀ C₀ hσ hc b
    extra (m.val + 1) (by omega) (by omega) hb shells.short_sep shells.long_sep _ hPair
  calc
    (∑ i ∈ s.occupied, ∑ j ∈ Ninety153.residualNeighbors s.occupied s.point i δ b ρ,
      ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ)) =
      ∑ i ∈ s.occupied, ∑ j ∈ middleNeighbors s.occupied s.point i δ b ρ,
        ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ) := by
      exact Finset.sum_congr rfl fun i hi => by
        rw [residualNeighbors_eq_middleNeighbors hi shells.global_sep]
    _ ≤ _ := shells.middle

/-- The uniform overlap coefficient used by the endpoint that sums all
dyadic levels. -/
theorem overlap_of_manuscript_shells_uniform
    {d : ℕ} {T B : Type*} [Fintype T] [DecidableEq T] [LinearOrder B]
    {μ : Measure (Kakeya.Space (d + 1))} {tubes : T → Set (Kakeya.Space (d + 1))}
    {m V} (s : CylinderLevel (B := B) μ tubes m V)
    (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ)
    (σ : ℝ≥0) (C : ℝ) (c D₀ C₀ : ℝ≥0) (hσ : 0 < σ) (hc : 0 < c)
    (extra : ℕ) (hC : 1 ≤ C) (hC_le : C ≤ (2 : ℝ) ^ extra)
    (shells : SeparatedCylinderShells s δ σ C c C₀)
    (hPair : ∀ i ∈ s.occupied, ∀ j ∈ s.occupied, 0 < dist (s.point i) (s.point j) →
      ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ) ≤
        (D₀ : ℝ) / dist (s.point i) (s.point j) ^ d) :
    GlobalOrderedOverlapBound
      (shellOverlapConstant d extra σ c D₀ C₀ * (Nat.log 2 (Fintype.card T) + 1 : ℕ) : ℝ≥0)
      s.occupied (membershipPattern tubes ∘ s.point) := by
  have h := overlap_of_manuscript_shells s hd δ hδ σ C c D₀ C₀ hσ hc extra hC hC_le shells hPair
  have hm : m.val + 1 ≤ Nat.log 2 (Fintype.card T) + 1 := Nat.succ_le_of_lt m.isLt
  have hm₀ : ((m.val + 1 : ℕ) : ℝ≥0) ≤ (Nat.log 2 (Fintype.card T) + 1 : ℕ) := by
    exact_mod_cast hm
  unfold GlobalOrderedOverlapBound at h ⊢
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
  have hK : 0 ≤ shellOverlapConstant d extra σ c D₀ C₀ := zero_le
  exact_mod_cast mul_le_mul_of_nonneg_left hm₀ hK

end Kakeya.Ninety159
