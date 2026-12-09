module

public import Kakeya.Ninety153PairGeometry
public import Mathlib.Topology.MetricSpace.CoveringNumbers

@[expose] public section

open MeasureTheory TopologicalSpace
open scoped BigOperators ENNReal NNReal

namespace Kakeya.Ninety182

open Kakeya.Conditional Kakeya.Eighty4 Kakeya.Ninety21 Kakeya.Ninety109

private theorem two_mul_lt_dist_of_isSeparated {X : Type*} [MetricSpace X]
    {S : Set X} {r : ℝ≥0} (hSep : Metric.IsSeparated (2 * r : ℝ≥0) S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    2 * (r : ℝ) < dist x y := by
  have h : ((2 * r : ℝ≥0) : ℝ≥0∞) < edist x y := hSep hx hy hxy
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h
  simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg _)).mp h

/-- Equal-radius Vitali selection for a set of centers in a separable metric
space. The strict separation gives disjoint closed and open balls of radius
`r`. The center bound gives both forms of the triple-ball cover. -/
theorem exists_countable_vitali_centers {X : Type*} [MetricSpace X] [SeparableSpace X]
    (E : Set X) (r : ℝ≥0) (hr : 0 < r) :
    ∃ S ⊆ E, S.Countable ∧ Metric.IsSeparated (2 * r : ℝ≥0) S ∧
      Metric.IsCover (2 * r) E S := by
  classical
  let candidates : Set (Set X) := {S | S ⊆ E ∧ Metric.IsSeparated (2 * r : ℝ≥0) S}
  obtain ⟨S, hS⟩ := zorn_subset candidates (by
    intro C hC hChain
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun U hU => Set.subset_sUnion_of_mem hU⟩
    · exact Set.sUnion_subset fun U hU => (hC hU).1
    · intro x hx y hy hxy
      obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp hx
      obtain ⟨V, hV, hyV⟩ := Set.mem_sUnion.mp hy
      rcases hChain.total hU hV with h | h
      · exact (hC hV).2 (h hxU) hyV hxy
      · exact (hC hU).2 hxU (h hyV) hxy)
  obtain ⟨hSE, hSep⟩ := hS.1
  refine ⟨S, hSE, ?_, hSep, Metric.IsCover.of_maximal_isSeparated hS⟩
  apply Set.PairwiseDisjoint.countable_of_isOpen
    (s := fun x => Metric.ball x (r : ℝ))
  · intro x hx y hy hxy
    apply Metric.ball_disjoint_ball
    simpa only [two_mul] using (two_mul_lt_dist_of_isSeparated hSep hx hy hxy).le
  · exact fun _ _ => Metric.isOpen_ball
  · exact fun x _ => ⟨x, Metric.mem_ball_self (by exact_mod_cast hr)⟩

/-- The same countable Vitali selection works for open and closed Euclidean
balls. Triple dilates cover the original union and give the volume bound. -/
theorem exists_equal_radius_vitali {n : ℕ} (E : Set (Space n)) (r : ℝ≥0) (hr : 0 < r) :
    ∃ S : Set (Space n), S ⊆ E ∧ S.Countable ∧
      S.PairwiseDisjoint (fun x => Metric.ball x (r : ℝ)) ∧
      S.PairwiseDisjoint (fun x => Metric.closedBall x (r : ℝ)) ∧
      (⋃ y : E, Metric.ball (y : Space n) (r : ℝ)) ⊆
        (⋃ z : S, Metric.ball (z : Space n) (3 * (r : ℝ))) ∧
      (⋃ y : E, Metric.closedBall (y : Space n) (r : ℝ)) ⊆
        (⋃ z : S, Metric.closedBall (z : Space n) (3 * (r : ℝ))) ∧
      volume (⋃ y : E, Metric.ball (y : Space n) (r : ℝ)) ≤
        (3 : ℝ≥0∞) ^ n * (∑' z : S, volume (Metric.ball (z : Space n) (r : ℝ))) ∧
      volume (⋃ y : E, Metric.closedBall (y : Space n) (r : ℝ)) ≤
        (3 : ℝ≥0∞) ^ n * ∑' z : S, volume (Metric.closedBall (z : Space n) (r : ℝ)) := by
  obtain ⟨S, hSE, hCount, hSep, hCover⟩ := exists_countable_vitali_centers E r hr
  let : Countable S := hCount.to_subtype
  have hDist (y : E) : ∃ z : S, dist (y : Space n) (z : Space n) ≤ 2 * (r : ℝ) := by
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (hCover.subset_iUnion_closedBall y.property)
    exact ⟨⟨z, hz⟩, by simpa using Metric.mem_closedBall.mp hyz⟩
  have hOpen : (⋃ y : E, Metric.ball (y : Space n) (r : ℝ)) ⊆
      (⋃ z : S, Metric.ball (z : Space n) (3 * (r : ℝ))) := by
    intro p hp
    obtain ⟨y, hpy⟩ := Set.mem_iUnion.mp hp
    obtain ⟨z, hyz⟩ := hDist y
    refine Set.mem_iUnion.mpr ⟨z, Metric.mem_ball.mpr ?_⟩
    linarith [Metric.mem_ball.mp hpy, dist_triangle p (y : Space n) (z : Space n)]
  have hClosed : (⋃ y : E, Metric.closedBall (y : Space n) (r : ℝ)) ⊆
      (⋃ z : S, Metric.closedBall (z : Space n) (3 * (r : ℝ))) := by
    intro p hp
    obtain ⟨y, hpy⟩ := Set.mem_iUnion.mp hp
    obtain ⟨z, hyz⟩ := hDist y
    refine Set.mem_iUnion.mpr ⟨z, Metric.mem_closedBall.mpr ?_⟩
    linarith [Metric.mem_closedBall.mp hpy, dist_triangle p (y : Space n) (z : Space n)]
  have hOpenVolume (z : Space n) :
      volume (Metric.ball z (3 * (r : ℝ))) = (3 : ℝ≥0∞) ^ n * volume (Metric.ball z (r : ℝ)) := by
    rw [Measure.addHaar_ball_mul_of_pos volume z (by norm_num : (0 : ℝ) < 3),
      ← Measure.addHaar_ball_center volume z (r : ℝ), finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hClosedVolume (z : Space n) :
      volume (Metric.closedBall z (3 * (r : ℝ))) =
        (3 : ℝ≥0∞) ^ n * volume (Metric.closedBall z (r : ℝ)) := by
    rw [Measure.addHaar_closedBall_mul_of_pos volume z (by norm_num : (0 : ℝ) < 3),
      ← Measure.addHaar_closedBall_center volume z (r : ℝ), finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hDisjoint : S.PairwiseDisjoint (fun x => Metric.closedBall x (r : ℝ)) := by
    intro x hx y hy hxy
    apply Metric.closedBall_disjoint_closedBall
    simpa only [two_mul] using two_mul_lt_dist_of_isSeparated hSep hx hy hxy
  refine ⟨S, hSE, hCount, hDisjoint.mono (fun _ => Metric.ball_subset_closedBall),
    hDisjoint, hOpen, hClosed, ?_, ?_⟩
  · refine (measure_mono hOpen).trans ((measure_iUnion_le _).trans_eq ?_)
    simp_rw [hOpenVolume, ENNReal.tsum_mul_left]
  · refine (measure_mono hClosed).trans ((measure_iUnion_le _).trans_eq ?_)
    simp_rw [hClosedVolume, ENNReal.tsum_mul_left]

/-- The occupied balls of a Vitali cover of one dyadic level, indexed in order. -/
structure VitaliLevel {n : ℕ} {T : Type*} [Fintype T]
    (tubes : T → Set (Space n)) (m : DyadicIndex (Fintype.card T)) (δ : ℝ) where
  count : ℕ
  center : Fin count → Space n
  center_mem : ∀ i, center i ∈ concreteDyadicBand tubes m
  separated : ∀ i j, i ≠ j → 2 * δ ≤ dist (center i) (center j)
  cover : concreteDyadicBand tubes m ⊆ ⋃ i, Metric.ball (center i) (3 * δ)

/-- A bounded set in a proper metric space admits finitely many internally
chosen centers, separated by twice the radius and covering at triple radius. -/
theorem exists_finite_vitali_centers {X : Type*} [MetricSpace X] [ProperSpace X] [SeparableSpace X]
    {E : Set X} (hE : Bornology.IsBounded E) {r : ℝ} (hr : 0 < r) :
    ∃ (R : ℕ) (x : Fin R → X),
      (∀ i, x i ∈ E) ∧ (∀ i j, i ≠ j → 2 * r ≤ dist (x i) (x j)) ∧
      E ⊆ ⋃ i, Metric.ball (x i) (3 * r) := by
  classical
  let radius : ℝ≥0 := ⟨r, hr.le⟩
  have hRadius : 0 < radius := hr
  obtain ⟨S, hSE, _, hSsep, hScover⟩ := exists_countable_vitali_centers E radius hRadius
  obtain ⟨C, _, hCfinite, hC⟩ := Metric.exists_finite_isCover_of_isCompact_closure
    (ε := radius) hRadius.ne' hE.isCompact_closure
  have hSfinite : S.Finite := by
    apply Set.encard_ne_top_iff.mp
    exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hCfinite)
      ((hSsep.encard_le_packingNumber hSE).trans
        ((Metric.packingNumber_two_mul_le_externalCoveringNumber radius E).trans
          hC.externalCoveringNumber_le_encard))
  let : Fintype S := hSfinite.fintype
  let e := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, fun i => (e i : X), fun i => hSE (e i).2, ?_, ?_⟩
  · intro i j hij
    have hne : (e i : X) ≠ (e j : X) := fun h => hij (e.injective (Subtype.ext h))
    exact (two_mul_lt_dist_of_isSeparated hSsep (e i).2 (e j).2 hne).le
  · intro y hy
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (hScover.subset_iUnion_closedBall hy)
    refine Set.mem_iUnion.mpr ⟨e.symm ⟨z, hz⟩, ?_⟩
    have hle := Metric.mem_closedBall.mp hyz
    rw [NNReal.coe_mul, NNReal.coe_ofNat] at hle
    change dist y z ≤ 2 * r at hle
    have hlt : dist y z < 3 * r := by linarith
    change y ∈ Metric.ball ((e (e.symm ⟨z, hz⟩)) : X) (3 * r)
    rw [e.apply_symm_apply]
    exact Metric.mem_ball.mpr hlt

/-- Each level of a concrete tube family has a finite Vitali cover by balls
centered on that level. -/
theorem exists_vitaliLevel {T : Type*} [Fintype T] {d : ℕ} {A : ℝ≥0}
    (f : TubeFamily T d A) (m : DyadicIndex (Fintype.card T)) :
    Nonempty (VitaliLevel f.tube m f.δ) := by
  classical
  obtain ⟨R, x, hx, hsep, hcover⟩ := exists_finite_vitali_centers (f.bounded m) f.positive
  exact ⟨⟨R, x, hx, hsep, hcover⟩⟩

/-- The volume contribution of a single triple ball, divided by `δ ^ n`. -/
noncomputable def ballVolumeConstant (n : ℕ) : ℝ :=
  (3 : ℝ) ^ n * (volume : Measure (Space n)).real (Metric.ball 0 1)

theorem ballVolumeConstant_nonneg (n : ℕ) : 0 ≤ ballVolumeConstant n := by
  unfold ballVolumeConstant
  exact mul_nonneg (by positivity) measureReal_nonneg

namespace VitaliLevel

variable {n : ℕ} {T : Type*} [Fintype T] {tubes : T → Set (Space n)}
    {m : DyadicIndex (Fintype.card T)} {δ : ℝ} (v : VitaliLevel tubes m δ)

/-- The undilated Vitali balls are pairwise disjoint. -/
theorem disjoint_balls : Pairwise (fun i j =>
    Disjoint (Metric.ball (v.center i) δ) (Metric.ball (v.center j) δ)) := by
  intro i j hij
  exact Metric.ball_disjoint_ball (by simpa only [two_mul] using v.separated i j hij)

/-- All tubes through a center contribute to the incidence count. -/
noncomputable def incidence [DecidableEq T] (i : Fin v.count) : Finset T :=
  membershipPattern tubes (v.center i)

theorem incidence_card [DecidableEq T] (i : Fin v.count) :
    dyadicScale (Fintype.card T) m ≤ ((v.incidence i).card : ℝ) ∧
      ((v.incidence i).card : ℝ) < 2 * dyadicScale (Fintype.card T) m := by
  have h := v.center_mem i
  change _ ≤ tubeMultiplicity tubes (v.center i) ∧ tubeMultiplicity tubes (v.center i) < _ at h
  rw [tubeMultiplicity_eq_count] at h
  exact h

/-- Covering the level by triple balls bounds its mass by the number of centers
times the volume of one triple ball. -/
theorem mass_bound (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (hμ : μ ≤ volume) (hδ : 0 < δ) (hT : ∀ t, MeasurableSet (tubes t)) :
    mass μ (concreteDyadicBand tubes m) ≤ v.count * (ballVolumeConstant n * δ ^ n) := by
  have hcover := mass_le_sum μ (concreteDyadicBand tubes m)
    (fun i => Metric.ball (v.center i) (3 * δ)) (concreteDyadicBand_measurable tubes hT m)
    (fun _ => measurableSet_ball) (fun x hx => Set.mem_iUnion.mp (v.cover hx))
  refine hcover.trans ?_
  have hBall (i : Fin v.count) : mass μ (Metric.ball (v.center i) (3 * δ)) ≤
      ballVolumeConstant n * δ ^ n := by
    rw [conditional_mass_eq_measure_toReal _ _ measurableSet_ball]
    refine (ENNReal.toReal_mono measure_ball_lt_top.ne (hμ _)).trans_eq ?_
    rw [Measure.addHaar_ball_of_pos volume _ (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ballVolumeConstant, measureReal_def, finrank_euclideanSpace_fin]
    rw [mul_pow]
    ring
  calc
    _ ≤ ∑ _ : Fin v.count, ballVolumeConstant n * δ ^ n :=
      Finset.sum_le_sum fun i _ => hBall i
    _ = _ := by simp

end VitaliLevel
end Kakeya.Ninety182
