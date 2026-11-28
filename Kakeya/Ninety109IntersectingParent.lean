module

public import Kakeya.Ninety21Theorem46Hall
public import Kakeya.Ninety125MaxDegree

/-!
# Intersecting parent for regular pieces

Redesign of the parent map used for the max-degree argument:
instead of the non-intersecting Hall representative, choose (for each
regular piece) an original tube that actually intersects the piece.

The existence proof uses the existing `hTrimmed` axiom of `RetainedDyadicData`:
every remaining retained piece is already contained in the tube of its
data-parent, and is non-empty.

For fibres defined by shared incidence, the fibre over `ℓ` recovers the
full incident set of `ℓ`. Fibres defined by a fixed parent map require
`MaxDegreeDominates` for the corresponding equality.
-/

@[expose] public section

namespace Kakeya.Ninety21

open MeasureTheory

variable {X T K : Type*} [MeasurableSpace X] [Fintype T]

/-- Every regular label meets at least one original tube.
Immediate from `RetainedDyadicData.hTrimmed` + `hNonempty`: the data-parent
already intersects the piece. -/
theorem exists_intersecting_tube
    (μ : Measure X) (tubes : T → Set X) (n : ℕ)
    (s : RetainedDyadicData (K := K) μ tubes n)
    (m : Kakeya.Eighty4.DyadicIndex (Fintype.card T))
    (i : PaperRegularLabel μ tubes n s m) :
    ∃ ℓ : T, (s.retainedPiece m (Sum.inr i.val) ∩ tubes ℓ).Nonempty := by
  refine ⟨s.parent m i.val, ?_⟩
  have hsub : s.retainedPiece m (Sum.inr i.val) ⊆ tubes (s.parent m i.val) :=
    (s.hTrimmed m i.val).trans Set.inter_subset_left
  have hne : (s.retainedPiece m (Sum.inr i.val)).Nonempty :=
    s.hNonempty m (Sum.inr i.val)
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, hx, hsub hx⟩

/-- Parent that is guaranteed to intersect the regular piece.
We simply reuse the data-parent already present in `RetainedDyadicData`;
it is known to meet the piece by `hTrimmed`. -/
noncomputable def intersectingParent
    (μ : Measure X) (tubes : T → Set X) (n : ℕ)
    (s : RetainedDyadicData (K := K) μ tubes n)
    (m : Kakeya.Eighty4.DyadicIndex (Fintype.card T))
    (i : PaperRegularLabel μ tubes n s m) : T :=
  s.parent m i.val

/-- The chosen parent meets the piece. -/
theorem intersectingParent_hits
    (μ : Measure X) (tubes : T → Set X) (n : ℕ)
    (s : RetainedDyadicData (K := K) μ tubes n)
    (m : Kakeya.Eighty4.DyadicIndex (Fintype.card T))
    (i : PaperRegularLabel μ tubes n s m) :
    (s.retainedPiece m (Sum.inr i.val) ∩
      tubes (intersectingParent μ tubes n s m i)).Nonempty := by
  have hsub : s.retainedPiece m (Sum.inr i.val) ⊆
      tubes (intersectingParent μ tubes n s m i) :=
    (s.hTrimmed m i.val).trans Set.inter_subset_left
  obtain ⟨x, hx⟩ := s.hNonempty m (Sum.inr i.val)
  exact ⟨x, hx, hsub hx⟩

/-- The intersecting parent is exactly the data-parent. -/
theorem intersectingParent_eq_dataParent
    (μ : Measure X) (tubes : T → Set X) (n : ℕ)
    (s : RetainedDyadicData (K := K) μ tubes n)
    (m : Kakeya.Eighty4.DyadicIndex (Fintype.card T))
    (i : PaperRegularLabel μ tubes n s m) :
    intersectingParent μ tubes n s m i = s.parent m i.val :=
  rfl

end Kakeya.Ninety21

namespace Kakeya.Ninety109

open Kakeya.Ninety21 MeasureTheory
open scoped NNReal

variable {T L : Type*} [Fintype T] [Nonempty T] [DecidableEq T]
variable (R : Finset L) (I : L → Finset T)

/-! ## Shared incidence -/

/-- The number of regular pieces met by both tubes `c` and `ℓ`. -/
def jointIncidenceDegree (c ℓ : T) : ℕ :=
  ((incidentLabels R I ℓ).filter fun j => c ∈ I j).card

/-- Largest number of labels incident to ℓ that also meet a common tube c. -/
noncomputable def maxFibreDegree (ℓ : T) : ℕ :=
  open Classical in
  (Finset.univ.image fun c : T => jointIncidenceDegree R I c ℓ).max'
    (Finset.univ_nonempty.image _)

theorem maxFibreDegree_le_global (ℓ : T) :
    maxFibreDegree R I ℓ ≤ (incidentLabels R I ℓ).card := by
  classical
  let S := incidentLabels R I ℓ
  let degree := fun c : T => jointIncidenceDegree R I c ℓ
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp
    ((Finset.univ.image degree).max'_mem (Finset.univ_nonempty.image _))
  unfold maxFibreDegree
  change (Finset.univ.image degree).max' _ ≤ S.card
  rw [← hc]
  exact Finset.card_le_card (Finset.filter_subset _ S)

omit [Fintype T] [Nonempty T] in
/-- Taking both tube indices equal recovers the full incidence degree. -/
theorem jointIncidenceDegree_self (ℓ : T) :
    jointIncidenceDegree R I ℓ ℓ = (incidentLabels R I ℓ).card := by
  simp [jointIncidenceDegree, incidentLabels, Finset.filter_filter]

/-- Taking c = ℓ recovers the full incident set, so the max is exact. -/
theorem maxFibreDegree_eq_global (ℓ : T) :
    maxFibreDegree R I ℓ = (incidentLabels R I ℓ).card := by
  classical
  apply le_antisymm (maxFibreDegree_le_global R I ℓ)
  rw [← jointIncidenceDegree_self R I ℓ]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem
    (fun c : T => jointIncidenceDegree R I c ℓ) (Finset.mem_univ ℓ))

/-- Always true: the fibre over ℓ itself realises the full degree. -/
def FibreMaxDominates : Prop :=
  ∀ ℓ, (incidentLabels R I ℓ).card ≤ maxFibreDegree R I ℓ

theorem FibreMaxDominates_always : FibreMaxDominates R I := fun ℓ =>
  (maxFibreDegree_eq_global R I ℓ).ge

theorem degree_threshold_eq_of_fibreMax (h : FibreMaxDominates R I)
    (i : L) (k : ℕ) :
    ((I i).filter fun ℓ => k ≤ (incidentLabels R I ℓ).card) =
      (I i).filter fun ℓ => k ≤ maxFibreDegree R I ℓ := by
  classical
  ext ℓ
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ =>
    ⟨fun hk => hk.trans (h ℓ),
     fun hk => hk.trans (maxFibreDegree_le_global R I ℓ)⟩

omit [Fintype T] [Nonempty T] in
/-- The concentrating tube may be taken to be ℓ itself. -/
theorem exists_concentrating_fibre (ℓ : T) :
    incidentLabels R I ℓ =
      open Classical in
      (incidentLabels R I ℓ).filter fun j => ℓ ∈ I j := by
  classical
  ext j
  simp only [Finset.mem_filter, incidentLabels]
  constructor
  · rintro ⟨hjR, hjI⟩
    exact ⟨⟨hjR, hjI⟩, hjI⟩
  · rintro ⟨⟨hjR, hjI⟩, _⟩
    exact ⟨hjR, hjI⟩

/-! ## Heavy incident counts `m_{i,k}` and double counting -/

section HeavyIncidents

variable {T L : Type*} [Fintype T] [Nonempty T] [DecidableEq T]
variable (R : Finset L) (I : L → Finset T)

/-- Global degree `d(ℓ) = #{i ∈ R : ℓ ∈ I i}`. -/
def globalTubeDegree (ℓ : T) : ℕ :=
  (incidentLabels R I ℓ).card

/-- Degree `d_c(ℓ)` of tube `ℓ` restricted to labels in `R` with parent `c`. -/
def parentFibreDegree [DecidableEq L] (parent : L → T) (c ℓ : T) : ℕ :=
  ((incidentLabels R I ℓ).filter fun j => parent j = c).card

/-- Maximum over `c : T` of `d_c(ℓ)`: `max_c d_c(ℓ)`. -/
noncomputable def maxParentFibreDegree [DecidableEq L] (parent : L → T) (ℓ : T) : ℕ :=
  maxParentDegree R I parent ℓ

/-- `max_c d_c(ℓ)` is always at least `d_c(ℓ)` for any `c : T`. -/
theorem parentFibreDegree_le_max [DecidableEq L] (parent : L → T) (c ℓ : T) :
    parentFibreDegree R I parent c ℓ ≤ maxParentFibreDegree R I parent ℓ := by
  classical
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun c' : T => parentFibreDegree R I parent c' ℓ)
      (Finset.mem_univ c))

/-- `max_c d_c(ℓ)` is at most the total degree `d(ℓ)`. -/
theorem maxParentFibreDegree_le_global [DecidableEq L] (parent : L → T) (ℓ : T) :
    maxParentFibreDegree R I parent ℓ ≤ globalTubeDegree R I ℓ :=
  maxParentDegree_le_globalDegree R I parent ℓ

theorem maxParentFibreDegree_eq_global_of_maxDegree [DecidableEq L] (parent : L → T)
    (h : MaxDegreeDominates R I parent) (ℓ : T) :
    maxParentFibreDegree R I parent ℓ = globalTubeDegree R I ℓ :=
  le_antisymm (maxParentFibreDegree_le_global R I parent ℓ) (h ℓ)

/-- Level set `J_k = {ℓ ∈ univ : k ≤ d(ℓ)}`. -/
def degreeLevelSet (k : ℕ) : Finset T :=
  Finset.univ.filter fun ℓ => k ≤ globalTubeDegree R I ℓ

/-- Truncated/level-restricted degree `d_k(ℓ) = d(ℓ) · 1_{k ≤ d(ℓ)}(ℓ)`. -/
def levelRestrictedDegree (k : ℕ) (ℓ : T) : ℕ :=
  if k ≤ globalTubeDegree R I ℓ then globalTubeDegree R I ℓ else 0

/-- Level-restricted incident set `I_{i,k} = {ℓ ∈ I i : k ≤ d(ℓ)}`. -/
def levelIncidentSet (i : L) (k : ℕ) : Finset T :=
  (I i).filter fun ℓ => k ≤ globalTubeDegree R I ℓ

omit [Fintype T] [Nonempty T] in
/-- A localized hairbrush is chosen by maximizing the size of the global incidence tail.
If its stem has degree exactly `k` and meets the selected piece, it belongs to the hairbrush. -/
theorem exists_dominating_hairbrush (S : Finset L) (hS : S.Nonempty)
    (parent : L → T) (k : ℕ) :
    ∃ i ∈ S,
      (∀ j ∈ S, (levelIncidentSet R I j k).card ≤ (levelIncidentSet R I i k).card) ∧
      (parent i ∈ I i → jointIncidenceDegree R I (parent i) (parent i) = k →
        parent i ∈ levelIncidentSet R I i k) := by
  obtain ⟨i, hi, hmax⟩ :=
    Finset.exists_max_image S (fun j => (levelIncidentSet R I j k).card) hS
  refine ⟨i, hi, hmax, fun hhit hdegree => Finset.mem_filter.mpr ⟨hhit, ?_⟩⟩
  rw [jointIncidenceDegree_self] at hdegree
  exact hdegree.ge

/-- Heavy incident set `H_{i,k} = {ℓ ∈ I i : k ≤ max_c d_c(ℓ)}`. -/
noncomputable def heavyIncidentSet [DecidableEq L] (parent : L → T) (i : L) (k : ℕ) :
    Finset T :=
  open Classical in
  (I i).filter fun ℓ => k ≤ maxParentFibreDegree R I parent ℓ

/-- Count `m_{i,k} = |H_{i,k}|`. -/
noncomputable def heavyIncidentCount [DecidableEq L] (parent : L → T) (i : L) (k : ℕ) :
    ℕ :=
  (heavyIncidentSet R I parent i k).card

/-- Remainder set `{ℓ ∈ I i : max_c d_c(ℓ) < k ∧ k ≤ d(ℓ)}`. -/
noncomputable def heavyRemainderSet [DecidableEq L] (parent : L → T) (i : L) (k : ℕ) :
    Finset T :=
  open Classical in
  (I i).filter fun ℓ => maxParentFibreDegree R I parent ℓ < k ∧ k ≤ globalTubeDegree R I ℓ

/-- When `d(ℓ) ≤ max_c d_c(ℓ)` for all `ℓ`, the remainder set is empty. -/
theorem heavyRemainderSet_eq_empty_of_global_le_max
    [DecidableEq L] (parent : L → T) (i : L) (k : ℕ)
    (hge : ∀ ℓ : T, globalTubeDegree R I ℓ ≤ maxParentFibreDegree R I parent ℓ) :
    heavyRemainderSet R I parent i k = ∅ := by
  classical
  ext ℓ
  simp only [heavyRemainderSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _ hlt hglobal
  have hmax := hge ℓ
  omega

/-- When `d(ℓ) ≤ max_c d_c(ℓ)` for all `ℓ`, `|H_{i,k}| = |I_{i,k}|`. -/
theorem heavyIncidentCount_eq_levelIncident_card_of_global_le_max
    [DecidableEq L] (parent : L → T) (i : L) (k : ℕ)
    (hge : ∀ ℓ : T, globalTubeDegree R I ℓ ≤ maxParentFibreDegree R I parent ℓ) :
    heavyIncidentCount R I parent i k = (levelIncidentSet R I i k).card := by
  classical
  unfold heavyIncidentCount heavyIncidentSet levelIncidentSet
  congr 1
  ext ℓ
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  have hmax := hge ℓ
  have hle := maxParentFibreDegree_le_global R I parent ℓ
  omega

omit [Nonempty T] in
/-- Double counting: `∑_{ℓ ∈ univ} d_k(ℓ) = ∑_{i ∈ R} |I_{i,k}|`. -/
theorem sum_levelRestrictedDegree_eq_sum_levelIncident_card (k : ℕ) :
    (∑ ℓ : T, levelRestrictedDegree R I k ℓ) =
      ∑ i ∈ R, (levelIncidentSet R I i k).card := by
  classical
  have hleft :
      (∑ ℓ : T, levelRestrictedDegree R I k ℓ) =
        ∑ ℓ : T, ∑ i ∈ R,
          if k ≤ globalTubeDegree R I ℓ ∧ ℓ ∈ I i then 1 else 0 := by
    refine Finset.sum_congr (rfl : (Finset.univ : Finset T) = Finset.univ) fun ℓ _ => ?_
    by_cases hk : k ≤ globalTubeDegree R I ℓ
    · have hdeg :
          globalTubeDegree R I ℓ =
            ∑ i ∈ R, if ℓ ∈ I i then 1 else 0 := by
        unfold globalTubeDegree incidentLabels
        rw [Finset.card_filter]
      have hite :
          (∑ i ∈ R, if k ≤ globalTubeDegree R I ℓ ∧ ℓ ∈ I i then (1 : ℕ) else 0) =
            ∑ i ∈ R, if ℓ ∈ I i then (1 : ℕ) else 0 := by
        refine Finset.sum_congr (rfl : R = R) fun i _ => ?_
        by_cases hIi : ℓ ∈ I i <;> simp [hk, hIi]
      simpa [levelRestrictedDegree, hk, hite] using hdeg
    · simp [levelRestrictedDegree, hk]
  have hright :
      (∑ i ∈ R, (levelIncidentSet R I i k).card) =
        ∑ i ∈ R, ∑ ℓ : T,
          if k ≤ globalTubeDegree R I ℓ ∧ ℓ ∈ I i then 1 else 0 := by
    refine Finset.sum_congr (rfl : R = R) fun i _ => ?_
    unfold levelIncidentSet
    rw [← Finset.card_filter (fun ℓ : T => k ≤ globalTubeDegree R I ℓ ∧ ℓ ∈ I i)
      Finset.univ]
    congr 1
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hleft, hright]
  exact Finset.sum_comm

/-- Combining the double count with `m_{i,k} = |I_{i,k}|` when `max_c d_c(ℓ) = d(ℓ)`. -/
theorem sum_levelRestrictedDegree_eq_sum_heavyIncidentCount
    [DecidableEq L] (parent : L → T) (k : ℕ)
    (heq : ∀ ℓ : T, maxParentFibreDegree R I parent ℓ = globalTubeDegree R I ℓ) :
    (∑ ℓ : T, levelRestrictedDegree R I k ℓ) =
      ∑ i ∈ R, heavyIncidentCount R I parent i k := by
  rw [sum_levelRestrictedDegree_eq_sum_levelIncident_card]
  refine Finset.sum_congr (rfl : R = R) fun i _ => ?_
  symm
  exact heavyIncidentCount_eq_levelIncident_card_of_global_le_max R I parent i k
    fun ℓ => (heq ℓ).ge

theorem heavyIncidentSet_subset_parent_tail [DecidableEq L] (parent : L → T)
    (h : MaxDegreeDominates R I parent) {i : L} (hi : i ∈ R) (k : ℕ) :
    heavyIncidentSet R I parent i k ⊆ Finset.univ.filter (fun ℓ =>
      k ≤ ((R.filter fun j => parent j = parent i).filter fun j => ℓ ∈ I j).card) := by
  classical
  intro ℓ hℓ
  obtain ⟨hI, hk⟩ := Finset.mem_filter.mp hℓ
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hk.trans
    ((maxParentFibreDegree_le_global R I parent ℓ).trans (Finset.card_le_card ?_))⟩
  intro j hj
  obtain ⟨hjR, hjI⟩ := Finset.mem_filter.mp hj
  have hp := parent_eq_of_maxDegree R I parent h (Finset.mem_filter.mpr ⟨hi, hI⟩) hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hjR, hp⟩, hjI⟩

/-- Tubes whose incidence count among the pieces assigned to `parent i` reaches `k`. -/
def parentIncidenceTail (parent : L → T) (i : L) (k : ℕ) : Finset T :=
  Finset.univ.filter fun ℓ =>
    k ≤ ((R.filter fun j => parent j = parent i).filter fun j => ℓ ∈ I j).card

/-- Members of the localized hairbrush outside the assigned-parent tail. -/
def parentRemainderSet (parent : L → T) (i : L) (k : ℕ) : Finset T :=
  levelIncidentSet R I i k \ parentIncidenceTail R I parent i k

/-- Max-degree dominance makes the remainder of every regular label vanish. -/
theorem parentRemainderSet_eq_empty_of_maxDegree (parent : L → T)
    (h : MaxDegreeDominates R I parent) {i : L} (hi : i ∈ R) (k : ℕ) :
    parentRemainderSet R I parent i k = ∅ := by
  classical
  apply Finset.sdiff_eq_empty_iff_subset.mpr
  intro ℓ hℓ
  obtain ⟨hI, hk⟩ := Finset.mem_filter.mp hℓ
  have hheavy : ℓ ∈ heavyIncidentSet R I parent i k :=
    Finset.mem_filter.mpr ⟨hI, hk.trans (h ℓ)⟩
  exact heavyIncidentSet_subset_parent_tail R I parent h hi k hheavy

variable [LinearOrder L]

omit [Nonempty T] in
/-- The weight on the degree level set is bounded by the restricted degree. -/
theorem weighted_degreeLevelSet_le_sum_levelRestrictedDegree (k : ℕ) :
    (k - 1) * (degreeLevelSet R I k).card ≤ ∑ ℓ : T, levelRestrictedDegree R I k ℓ := by
  rw [degreeLevelSet, Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ℓ _
  by_cases hk : k ≤ globalTubeDegree R I ℓ
  · simpa [levelRestrictedDegree, hk] using (Nat.sub_le k 1).trans hk
  · simp [levelRestrictedDegree, hk]

/-- The manuscript bounds the weighted ordered-tail sum by the sum of `m_{i,k}`. -/
theorem sum_orderedTail_le_sum_heavyIncidentCount (parent : L → T)
    (heq : ∀ ℓ : T, maxParentFibreDegree R I parent ℓ = globalTubeDegree R I ℓ) :
    (∑ k ∈ Finset.Icc 2 R.card, ∑ i ∈ R, (orderedTail R I i k).card) ≤
      ∑ k ∈ Finset.Icc 2 R.card, ∑ i ∈ R, heavyIncidentCount R I parent i k := by
  rw [orderedTail_sum_eq_weighted_degrees]
  simp_rw [← sum_levelRestrictedDegree_eq_sum_heavyIncidentCount R I parent _ heq]
  exact Finset.sum_le_sum fun k _ => weighted_degreeLevelSet_le_sum_levelRestrictedDegree R I k

/-- A tail bound for fixed-parent heavy incidences gives a global overlap bound under dominance. -/
theorem global_ordered_overlap_of_heavy_incident_tails {d : ℕ} (hd : 1 ≤ d)
    (K : ℝ≥0) (q : ℝ) (parent : L → T)
    (h : MaxDegreeDominates R I parent) (hlow : ∀ i ∈ R, q ≤ (I i).card)
    (htail : ∀ i ∈ R, ∀ k : ℕ, multipleThreshold d ≤ k →
      (heavyIncidentCount R I parent i k : ℝ) ≤ K * q * ((k : ℝ) ^ (d + 1))⁻¹) :
    GlobalOrderedOverlapBound (tailOverlapConstant d K) R I := by
  classical
  have hsum : (∑ i ∈ R, ∑ k ∈ Finset.Icc 2 R.card,
      (heavyIncidentCount R I parent i k : ℝ)) ≤
      tailOverlapConstant d K * ∑ i ∈ R, ((I i).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => sum_level_cards_le hd K q _ _ _ (hlow i hi)
      (fun _ => Finset.card_le_card (Finset.filter_subset _ _)) (htail i hi)
  have hheavy := (Nat.cast_le (α := ℝ)).mpr (sum_orderedTail_le_sum_heavyIncidentCount R I parent
    (maxParentFibreDegree_eq_global_of_maxDegree R I parent h))
  have hpairs := congrArg (fun n : ℕ => (n : ℝ)) (global_overlap_eq_sum_tails R I)
  push_cast at hheavy hpairs
  rw [Finset.sum_comm] at hsum
  unfold GlobalOrderedOverlapBound
  exact hpairs.le.trans (hheavy.trans hsum)

end HeavyIncidents

namespace TubeFamily

open Kakeya.Eighty4

variable {T : Type*} [Fintype T] [Nonempty T] {d : ℕ} {A : ℝ≥0} (f : TubeFamily T d A)

/-- The dominating hairbrush for retained regular pieces with stems of degree `k`. -/
theorem exists_regular_dominating_hairbrush [DecidableEq T]
    (m : DyadicIndex (Fintype.card T)) (k : ℕ)
    (S : Finset (PaperRegularLabel f.supportVolume f.tube (d + 2) f.pieces m))
    (hS : S.Nonempty) :
    let Label := PaperRegularLabel f.supportVolume f.tube (d + 2) f.pieces m
    let R := (Finset.univ : Finset Label)
    let P := fun i : Label => f.pieces.retainedPiece m (Sum.inr i.val)
    let I := incidence f.tube P
    let parent := intersectingParent f.supportVolume f.tube (d + 2) f.pieces m
    (∀ i ∈ S, globalTubeDegree R I (parent i) = k) →
      ∃ i ∈ S,
        parent i ∈ levelIncidentSet R I i k ∧
        (∀ ℓ ∈ levelIncidentSet R I i k, (f.tube ℓ ∩ P i).Nonempty) ∧
        ∀ j ∈ S, (levelIncidentSet R I j k).card ≤ (levelIncidentSet R I i k).card := by
  dsimp only
  intro hdegree
  let Label := PaperRegularLabel f.supportVolume f.tube (d + 2) f.pieces m
  let R := (Finset.univ : Finset Label)
  let P := fun i : Label => f.pieces.retainedPiece m (Sum.inr i.val)
  let I := incidence f.tube P
  let parent := intersectingParent f.supportVolume f.tube (d + 2) f.pieces m
  obtain ⟨i, hi, hmax, hstem⟩ := exists_dominating_hairbrush R I S hS parent k
  have hhit : parent i ∈ I i := by
    simpa [I, P, parent, incidence, Set.inter_comm] using
      intersectingParent_hits f.supportVolume f.tube (d + 2) f.pieces m i
  have hself : jointIncidenceDegree R I (parent i) (parent i) = k := by
    simpa only [jointIncidenceDegree_self, globalTubeDegree] using hdegree i hi
  refine ⟨i, hi, hstem hhit hself, ?_, hmax⟩
  intro ℓ hℓ
  have hI : ℓ ∈ I i := (Finset.mem_filter.mp hℓ).1
  simpa [I, incidence] using hI

open Classical in
/-- Bound each global tail by a dominating hairbrush with empty assigned-parent remainder. -/
theorem orderedOverlapApplication_of_parent_remainders_empty (hd : 1 ≤ d)
    (hempty : ∀ m, 8 ≤ dyadicScale (Fintype.card T) m →
      (f.candidates f.supportVolume).radius m ≤ 1 →
      let Label := PaperRegularLabel f.supportVolume f.tube (d + 2) f.pieces m
      let I := incidence f.tube (fun i : Label => f.pieces.retainedPiece m (Sum.inr i.val))
      let parent := intersectingParent f.supportVolume f.tube (d + 2) f.pieces m
      ∀ (i : Label) (k : ℕ), multipleThreshold d ≤ k →
        (∀ j : Label, (levelIncidentSet Finset.univ I j k).card ≤
          (levelIncidentSet Finset.univ I i k).card) →
        parentRemainderSet Finset.univ I parent i k = ∅) :
    f.OrderedOverlapApplication (tailOverlapConstant d (fixedParentTailConstant d A)) := by
  classical
  intro m hq hr
  let := f.regularOrder m
  let Label := PaperRegularLabel f.supportVolume f.tube (d + 2) f.pieces m
  let R := (Finset.univ : Finset Label)
  let I := incidence f.tube (fun i : Label => f.pieces.retainedPiece m (Sum.inr i.val))
  let parent := intersectingParent f.supportVolume f.tube (d + 2) f.pieces m
  change GlobalOrderedOverlapBound (tailOverlapConstant d (fixedParentTailConstant d A)) R I
  apply global_ordered_overlap_of_tails hd (fixedParentTailConstant d A)
    (dyadicScale (Fintype.card T) m) R I
  · exact fun i _ => retained_incidence_lower (s := f.pieces) (m := m) (Sum.inr i.val)
  · intro i hi k hk
    obtain ⟨j, _, hmax, _⟩ := exists_dominating_hairbrush R I R ⟨i, hi⟩ parent k
    have hglobal : orderedTail R I i k ⊆ levelIncidentSet R I i k := by
      intro ℓ hℓ
      obtain ⟨hI, hdegree⟩ := Finset.mem_filter.mp hℓ
      refine Finset.mem_filter.mpr ⟨hI, hdegree.trans (Finset.card_le_card ?_)⟩
      intro r hr
      obtain ⟨hrR, _, hrI⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hrR, hrI⟩
    have hlocal : levelIncidentSet R I j k ⊆ parentIncidenceTail R I parent j k :=
      Finset.sdiff_eq_empty_iff_subset.mp (hempty m hq hr j k hk
        (fun r => hmax r (Finset.mem_univ r)))
    calc
      ((orderedTail R I i k).card : ℝ) ≤ (levelIncidentSet R I i k).card :=
        Nat.cast_le.mpr (Finset.card_le_card hglobal)
      _ ≤ (levelIncidentSet R I j k).card := Nat.cast_le.mpr (hmax i hi)
      _ ≤ (parentIncidenceTail R I parent j k).card :=
        Nat.cast_le.mpr (Finset.card_le_card hlocal)
      _ ≤ _ := f.regular_parent_incidence_tail m (parent j) (f.pieces.hParent m j.val) hk

/-- Max-degree dominance is used to prove that the hairbrush remainder vanishes. -/
theorem orderedOverlapApplication_of_heavyIncidents (hd : 1 ≤ d) (h : f.MaxDegreeApplication) :
    f.OrderedOverlapApplication (tailOverlapConstant d (fixedParentTailConstant d A)) := by
  classical
  apply f.orderedOverlapApplication_of_parent_remainders_empty hd
  intro m hq hr
  dsimp only
  intro i k _ _
  exact parentRemainderSet_eq_empty_of_maxDegree _ _ _ (h m hq hr) (Finset.mem_univ i) k

/-- The logarithmic norm bound through the dominating hairbrush and remainder vanishing. -/
theorem logarithmic_norm_bound_of_hairbrush (hd : 1 ≤ d) (hN : 2 ≤ Fintype.card T)
    (h : f.MaxDegreeApplication) :
    let p := ((d + 2 : ℕ) : ℝ) / (((d + 2 : ℕ) : ℝ) - 1)
    (∫ x, tubeMultiplicity f.tube x ^ p) ^ p⁻¹ ≤
      (2 ^ p * levelConstant d A (fixedParentTailConstant d A) * (2 / Real.log 2)) ^ p⁻¹ *
        (Real.log (Fintype.card T)) ^ p⁻¹ :=
  f.logarithmic_norm_bound_of_orderedOverlap hd hN
    (f.orderedOverlapApplication_of_heavyIncidents hd h)

end TubeFamily

end Kakeya.Ninety109
