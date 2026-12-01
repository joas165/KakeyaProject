module
public import Kakeya.IncidenceOverlap
public import Kakeya.Eighty9DyadicSummation
public import Kakeya.Eighty9LevelBudget
public import Kakeya.Eighty9FiniteVitali

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace Kakeya.Ninety148

open Kakeya.Conditional Kakeya.Eighty4 Kakeya.Ninety109

/-- Partition a finitely covered level by assigning each point to the first
selected triple ball containing it. -/
theorem exists_global_vitali_cells {X B : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [LinearOrder B]
    (D : Finset B) (center : B → X) (ρ : ℝ) (hρ : 0 < ρ)
    (F : Set X) (hm : MeasurableSet F)
    (hcover : F ⊆ ⋃ b ∈ D, Metric.ball (center b) ρ) :
    ∃ A : Finset B, A ⊆ D ∧
      Set.PairwiseDisjoint (A : Set B) (fun b => Metric.ball (center b) ρ) ∧
      ∃ cell : B → Set X, Set.PairwiseDisjoint (A : Set B) cell ∧
        (∀ b ∈ A, MeasurableSet (cell b) ∧ cell b ⊆ Metric.ball (center b) (3 * ρ)) ∧
        (⋃ b ∈ A, cell b) = F := by
  classical
  obtain ⟨A, hAD, hd, hA⟩ :=
    exists_disjoint_equal_balls_cover_target D center ρ hρ F hcover
  let G (b : B) := Metric.ball (center b) (3 * ρ)
  let cell (b : B) := (F ∩ G b) \ (⋃ c ∈ A.filter (· < b), G c)
  refine ⟨A, hAD, hd, cell, ?_, ?_, ?_⟩
  · intro b hb c hc hbc
    rcases lt_or_gt_of_ne hbc with h | h
    · exact Set.disjoint_left.mpr fun x hx hy =>
        hy.2 (Set.mem_iUnion₂.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, h⟩, hx.1.2⟩)
    · exact Set.disjoint_left.mpr fun x hx hy =>
        hx.2 (Set.mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, h⟩, hy.1.2⟩)
  · intro b _
    refine ⟨(hm.inter Metric.isOpen_ball.measurableSet).diff ?_, fun _ hx => hx.1.2⟩
    exact Finset.measurableSet_biUnion _ fun _ _ => Metric.isOpen_ball.measurableSet
  · ext x
    constructor
    · intro hx
      obtain ⟨b, _, hxb⟩ := Set.mem_iUnion₂.mp hx
      exact hxb.1.1
    · intro hx
      let S := A.filter (fun b => x ∈ G b)
      obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp (hA hx)
      have hS : S.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, hxb⟩⟩
      have hmin := Finset.mem_filter.mp (S.min'_mem hS)
      refine Set.mem_iUnion₂.mpr ⟨S.min' hS, hmin.1, ⟨⟨hx, hmin.2⟩, ?_⟩⟩
      intro hprev
      obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hprev
      obtain ⟨hcA, hlt⟩ := Finset.mem_filter.mp hc
      exact (not_lt_of_ge (S.min'_le c (Finset.mem_filter.mpr ⟨hcA, hxc⟩))) hlt

/-- Choose exactly the dyadic number of tubes through a representative point. -/
theorem exists_point_incidences {X T : Type*} [Fintype T]
    (tubes : T → Set X) (m : DyadicIndex (Fintype.card T)) {x : X}
    (hx : x ∈ concreteDyadicBand tubes m) :
    ∃ J : Finset T, (J.card : ℝ) = dyadicScale (Fintype.card T) m ∧
      ∀ t ∈ J, x ∈ tubes t := by
  classical
  have h := hx.1
  rw [tubeMultiplicity_eq_count] at h
  unfold dyadicScale at h
  have hcard : (2 : ℕ) ^ m.val ≤ finiteTubeCount tubes x := by
    exact_mod_cast h
  obtain ⟨J, hsub, hJ⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨J, ?_, fun t ht => (Finset.mem_filter.mp (hsub ht)).2⟩
  unfold dyadicScale
  exact_mod_cast hJ

/-- Splitting the greedy gains by the global cells preserves their mass.
Zero-mass tube–ball intersections can be discarded. -/
theorem retained_mass_eq {X L : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (D : Finset L) (P : L → Set X)
    (hm : ∀ i ∈ D, MeasurableSet (P i))
    (hd : Set.PairwiseDisjoint (D : Set L) P) :
    open scoped Classical in
    (∑ i ∈ D.filter (fun i => 0 < mass μ (P i)), mass μ (P i)) =
      mass μ (⋃ i ∈ D, P i) := by
  classical
  have hmreal (E : Set X) (hE : MeasurableSet E) : mass μ E = μ.real E :=
    integral_indicator_one hE
  have hUnion : MeasurableSet (⋃ i ∈ D, P i) := D.measurableSet_biUnion hm
  rw [Finset.sum_filter, hmreal _ hUnion, measureReal_biUnion_finset hd hm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← hmreal _ (hm i hi)]
  split_ifs with h
  · rfl
  · exact (le_antisymm (le_of_not_gt h) (integral_nonneg (chi_nonneg (P i)))).symm

/-- The counting step applies to all retained tube–ball pairs, including
pairs with the same ball. -/
theorem retained_count {T L : Type*} [Fintype T] [DecidableEq T] [LinearOrder L]
    (R : Finset L) (J : L → Finset T) (q : ℝ) (K : ℝ≥0)
    (hJ : ∀ i ∈ R, ((J i).card : ℝ) = q)
    (hOverlap : GlobalOrderedOverlapBound K R J) :
    q * (R.card : ℝ) ≤ (1 + 2 * (K : ℝ)) * Fintype.card T := by
  have h := incidence_sum_of_global_ordered_overlap K R J hOverlap
  rw [Finset.sum_congr rfl hJ, Finset.sum_const, nsmul_eq_mul, mul_comm] at h
  exact h

/-- Analytic inputs on the retained tube–ball pairs from global Vitali
selection. The overlap estimate concerns the fixed representative incidences. -/
structure GlobalVitaliLevel {X T B : Type*} [MeasurableSpace X] [Fintype T]
    [DecidableEq T] [LinearOrder T] [LinearOrder B]
    (μ : Measure X) (tubes : T → Set X) (m : DyadicIndex (Fintype.card T))
    (H V : ℝ) where
  retained : Finset (T ×ₗ B)
  piece : T ×ₗ B → Set X
  point : T ×ₗ B → X
  incidences : T ×ₗ B → Finset T
  point_mem : ∀ i ∈ retained, point i ∈ piece i
  piece_subset : ∀ i ∈ retained, piece i ⊆ tubes i.1 ∩ concreteDyadicBand tubes m
  incidence_mem : ∀ i ∈ retained, ∀ t ∈ incidences i, point i ∈ tubes t
  incidence_card : ∀ i ∈ retained, ((incidences i).card : ℝ) = dyadicScale (Fintype.card T) m
  capture : mass μ (concreteDyadicBand tubes m) ≤ H * ∑ i ∈ retained, mass μ (piece i)
  volume : ∀ i ∈ retained, mass μ (piece i) ≤ V

/-- Choose representatives once for the retained family. -/
noncomputable def GlobalVitaliLevel.of_pieces
    {X T B : Type*} [MeasurableSpace X] [Fintype T] [DecidableEq T]
    [LinearOrder T] [LinearOrder B] {μ : Measure X} {tubes : T → Set X}
    {m : DyadicIndex (Fintype.card T)} {H V : ℝ}
    (R : Finset (T ×ₗ B)) (P : T ×ₗ B → Set X) (fallback : X)
    (hne : ∀ i ∈ R, (P i).Nonempty)
    (hsub : ∀ i ∈ R, P i ⊆ tubes i.1 ∩ concreteDyadicBand tubes m)
    (hcapture : mass μ (concreteDyadicBand tubes m) ≤ H * ∑ i ∈ R, mass μ (P i))
    (hvolume : ∀ i ∈ R, mass μ (P i) ≤ V) :
    GlobalVitaliLevel (B := B) μ tubes m H V := by
  classical
  let x (i : T ×ₗ B) : X := if hi : i ∈ R then (hne i hi).choose else fallback
  have hx (i) (hi : i ∈ R) : x i ∈ P i := by
    simpa only [x, dite_eq_left hi] using (hne i hi).choose_spec
  have hJ (i) (hi : i ∈ R) := exists_point_incidences tubes m (hsub i hi (hx i hi)).2
  let J (i : T ×ₗ B) : Finset T := if hi : i ∈ R then (hJ i hi).choose else ∅
  exact ⟨R, P, x, J, hx, hsub,
    fun i hi => by simpa only [J, dite_eq_left hi] using (hJ i hi).choose_spec.2,
    fun i hi => by simpa only [J, dite_eq_left hi] using (hJ i hi).choose_spec.1,
    hcapture, hvolume⟩

/-- Form the retained pieces by intersecting the selected gains with the global
cells. The union of the intersections is the captured greedy region. -/
noncomputable def GlobalVitaliLevel.of_partition
    {X T B : Type*} [MeasurableSpace X] [Fintype T] [DecidableEq T]
    [LinearOrder T] [LinearOrder B] {μ : Measure X} [IsFiniteMeasure μ]
    {tubes : T → Set X} {m : DyadicIndex (Fintype.card T)} {H V : ℝ}
    (D : Finset (T ×ₗ B)) (Q : T → Set X) (cell : B → Set X) (fallback : X)
    (hQ : ∀ t, Q t ⊆ tubes t ∩ concreteDyadicBand tubes m)
    (hm : ∀ i ∈ D, MeasurableSet (Q i.1 ∩ cell i.2))
    (hd : Set.PairwiseDisjoint (D : Set (T ×ₗ B)) (fun i => Q i.1 ∩ cell i.2))
    (hcapture : mass μ (concreteDyadicBand tubes m) ≤
      H * mass μ (⋃ i ∈ D, Q i.1 ∩ cell i.2))
    (hvolume : ∀ i ∈ D, mass μ (Q i.1 ∩ cell i.2) ≤ V) :
    GlobalVitaliLevel (B := B) μ tubes m H V := by
  classical
  let P (i : T ×ₗ B) := Q i.1 ∩ cell i.2
  let R := D.filter (fun i => 0 < mass μ (P i))
  apply GlobalVitaliLevel.of_pieces R P fallback
  · intro i hi
    have hpos := (Finset.mem_filter.mp hi).2
    by_contra! h
    rw [h] at hpos
    simp [mass, chi] at hpos
  · exact fun i _ x hx => hQ i.1 hx.1
  · rw [retained_mass_eq μ D P hm hd]
    exact hcapture
  · exact fun i hi => hvolume i (Finset.mem_filter.mp hi).1

theorem GlobalVitaliLevel.level_budget
    {X T B : Type*} [MeasurableSpace X] [Fintype T] [DecidableEq T]
    [LinearOrder T] [LinearOrder B] {μ : Measure X} {tubes : T → Set X}
    {m : DyadicIndex (Fintype.card T)} {H V : ℝ} {K : ℝ≥0}
    (s : GlobalVitaliLevel (B := B) μ tubes m H V)
    (hOverlap : GlobalOrderedOverlapBound K s.retained s.incidences)
    (hH : 0 ≤ H) (hV : 0 ≤ V) (a W : ℝ)
    (hVolume : dyadicScale (Fintype.card T) m ^ a * (Fintype.card T : ℝ) * V ≤ W) :
    dyadicScale (Fintype.card T) m ^ (1 + a) * mass μ (concreteDyadicBand tubes m) ≤
      H * W * (1 + 2 * (K : ℝ)) := by
  let q := dyadicScale (Fintype.card T) m
  have hq : 0 < q := dyadicScale_pos _ _
  have hqa := Real.rpow_nonneg hq.le a
  have hCount := retained_count s.retained s.incidences q K s.incidence_card hOverlap
  have hMass := Kakeya.Eighty9.localized_mass_le_card s.retained
    (fun i => mass μ (s.piece i)) _ H V hH s.capture s.volume
  change q ^ (1 + a) * _ ≤ _
  rw [Real.rpow_add hq, Real.rpow_one]
  calc
    _ ≤ (q * q ^ a) * (H * ((s.retained.card : ℝ) * V)) :=
      mul_le_mul_of_nonneg_left hMass (mul_nonneg hq.le hqa)
    _ = (H * q ^ a * V) * (q * s.retained.card) := by ring
    _ ≤ (H * q ^ a * V) * ((1 + 2 * (K : ℝ)) * Fintype.card T) :=
      mul_le_mul_of_nonneg_left hCount (by positivity)
    _ = (H * (1 + 2 * (K : ℝ))) * (q ^ a * Fintype.card T * V) := by ring
    _ ≤ _ := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left hVolume
          (mul_nonneg hH (by positivity : 0 ≤ 1 + 2 * (K : ℝ)))

/-- The manuscript's squared logarithmic moment estimate, conditional on the
global overlap bound and localized volume and capture at each level. -/
theorem logarithmic_squared_moment_of_global_vitali
    {X T B : Type*} [MeasurableSpace X] [Fintype T] [DecidableEq T]
    [LinearOrder T] [LinearOrder B] (μ : Measure X) [IsFiniteMeasure μ]
    (tubes : T → Set X) (a H W : ℝ) (ha : 0 ≤ a) (hH : 0 ≤ H)
    (C : ℝ≥0)
    (V : DyadicIndex (Fintype.card T) → ℝ)
    (s : ∀ m, GlobalVitaliLevel (B := B) μ tubes m H (V m))
    (hOverlap : ∀ m, GlobalOrderedOverlapBound
      ((C : ℝ) * ((Nat.log 2 (Fintype.card T) + 1 : ℕ) : ℝ))
      (s m).retained (s m).incidences)
    (hT : ∀ t, MeasurableSet (tubes t))
    (hV : ∀ m, 0 ≤ V m)
    (hVolume : ∀ m, dyadicScale (Fintype.card T) m ^ a * (Fintype.card T : ℝ) * V m ≤ W) :
    (∫ x, tubeMultiplicity tubes x ^ (1 + a) ∂μ) ≤
      (2 : ℝ) ^ (1 + a) * (H * W * (1 + 2 * (C : ℝ))) *
        ((Nat.log 2 (Fintype.card T) + 1 : ℕ) : ℝ) ^ 2 := by
  let L : ℝ := ((Nat.log 2 (Fintype.card T) + 1 : ℕ) : ℝ)
  have hL : 1 ≤ L := by dsimp [L]; exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _))
  have hW : 0 ≤ W := by
    let m : DyadicIndex (Fintype.card T) := ⟨0, Nat.succ_pos _⟩
    have hv := hV m
    have hnonneg : 0 ≤ dyadicScale (Fintype.card T) m ^ a * (Fintype.card T : ℝ) * V m := by
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (dyadicScale_pos _ _).le _) (by positivity)) hv
    exact hnonneg.trans (hVolume m)
  let K : ℝ≥0 := C * (Nat.log 2 (Fintype.card T) + 1 : ℕ)
  have hLevel (m) := (s m).level_budget (K := K) (hOverlap m) hH (hV m) a W (hVolume m)
  have h := Kakeya.Eighty9.logarithmic_moment_from_level_budgets μ tubes a
    (H * W * (1 + 2 * (C : ℝ) * L)) ha hT (by
      intro m
      simp only [K, NNReal.coe_mul, NNReal.coe_natCast] at hLevel
      simpa only [mul_assoc] using hLevel m)
  refine h.trans ?_
  change (2 : ℝ) ^ (1 + a) * (H * W * (1 + 2 * (C : ℝ) * L)) * L ≤
    (2 : ℝ) ^ (1 + a) * (H * W * (1 + 2 * (C : ℝ))) * L ^ 2
  calc
    _ ≤ (2 : ℝ) ^ (1 + a) * (H * W * ((1 + 2 * (C : ℝ)) * L)) * L := by
      gcongr
      linarith
    _ = _ := by ring

/-- The conditional Kakeya norm estimate at the dimension exponent. -/
theorem logarithmic_squared_norm_of_global_vitali
    {X T B : Type*} [MeasurableSpace X] [Fintype T] [DecidableEq T]
    [LinearOrder T] [LinearOrder B] (μ : Measure X) [IsFiniteMeasure μ]
    (tubes : T → Set X) (n : ℕ) (hn : 2 ≤ n) (H W : ℝ) (hH : 0 ≤ H)
    (C : ℝ≥0) (V : DyadicIndex (Fintype.card T) → ℝ)
    (s : ∀ m, GlobalVitaliLevel (B := B) μ tubes m H (V m))
    (hOverlap : ∀ m, GlobalOrderedOverlapBound
      ((C : ℝ) * ((Nat.log 2 (Fintype.card T) + 1 : ℕ) : ℝ))
      (s m).retained (s m).incidences)
    (hT : ∀ t, MeasurableSet (tubes t)) (hV : ∀ m, 0 ≤ V m)
    (hVolume : ∀ m, dyadicScale (Fintype.card T) m ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
      (Fintype.card T : ℝ) * V m ≤ W) :
    let p : ℝ := (n : ℝ) / ((n : ℝ) - 1)
    (∫ x, tubeMultiplicity tubes x ^ p ∂μ) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ((2 : ℝ) ^ p * (H * W * (1 + 2 * (C : ℝ))) *
        ((Nat.log 2 (Fintype.card T) + 1 : ℕ) : ℝ) ^ 2) ^
        (((n : ℝ) - 1) / (n : ℝ)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let a : ℝ := 1 / ((n : ℝ) - 1)
  have ha : 0 ≤ a := div_nonneg (by norm_num) (by linarith)
  have hm := logarithmic_squared_moment_of_global_vitali
    μ tubes a H W ha hH C V s hOverlap hT hV hVolume
  have hr := norm_of_moment_bound μ (tubeMultiplicity tubes) (1 + a) _
    (by linarith) hm (tubeMultiplicity_nonneg tubes)
  obtain ⟨hp, hinv⟩ := dimension_exponents n hn
  dsimp only [a] at hr
  rw [hinv, hp] at hr
  exact hr

end Kakeya.Ninety148
