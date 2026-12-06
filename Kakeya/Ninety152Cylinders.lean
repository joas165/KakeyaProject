module
public import Kakeya.Eighty9DyadicSummation
public import Kakeya.Eighty9ExactPattern
public import Kakeya.IncidenceOverlap
public import Kakeya.Ninety21QuantitativeCapPacking

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace Kakeya.Ninety152

open Kakeya.Conditional Kakeya.Eighty4 Kakeya.Ninety109

/-- Separation at scale `c * r` bounds the population of a shell of radius `r`. -/
theorem shell_card_le {k : ℕ} {B : Type*}
    (J : Finset B) (point : B → Kakeya.Space (k + 1)) (root : Kakeya.Space (k + 1))
    (c r : ℝ) (hc : 0 < c) (hr : 0 < r)
    (hNear : ∀ j ∈ J, dist (point j) root ≤ 2 * r)
    (hSep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → c * r ≤ dist (point i) (point j)) :
    (J.card : ℝ) ≤ (1 + 4 / c) ^ (k + 1) := by
  have h := Kakeya.Ninety21.finite_euclidean_projected_packing
    (fun j => point j - root) J (c * r) (2 * r) (mul_pos hc hr) (by positivity)
    (fun i hi j hj hij => by
      rw [dist_eq_norm, show point i - root - (point j - root) = point i - point j by abel,
        ← dist_eq_norm]
      exact hSep i hi j hj hij)
    (fun j hj => by simpa only [← dist_eq_norm] using hNear j hj)
  have hrw : 1 + 2 * (2 * r) / (c * r) = 1 + 4 / c := by
    field_simp [hc.ne', hr.ne']
    ring
  rw [hrw] at h
  exact h

/-- Sum a family of shell bounds, with an explicit residual family for each root.
The shell cover need only include pairs of positive weight. -/
theorem overlap_le_of_shells {B T : Type*} [LinearOrder B] [DecidableEq T]
    (R : Finset B) (I : B → Finset T) (H : Finset ℕ)
    (J : B → ℕ → Finset B) (residual : B → Finset B)
    (M : ℝ) (w : ℕ → ℝ)
    (hCover : ∀ i ∈ R, ∀ j ∈ R, i < j → (I i ∩ I j).Nonempty →
      j ∈ residual i ∨ ∃ h ∈ H, j ∈ J i h)
    (hCard : ∀ i ∈ R, ∀ h ∈ H, ((J i h).card : ℝ) ≤ M)
    (hWeight : ∀ i ∈ R, ∀ h ∈ H, ∀ j ∈ J i h, ((I i ∩ I j).card : ℝ) ≤ w h)
    (hw : ∀ h ∈ H, 0 ≤ w h) :
    (∑ i ∈ R, ∑ j ∈ R.filter (i < ·), ((I i ∩ I j).card : ℝ)) ≤
      (∑ i ∈ R, ∑ j ∈ residual i, ((I i ∩ I j).card : ℝ)) +
        (R.card : ℝ) * (M * ∑ h ∈ H, w h) := by
  classical
  let a (i j : B) : ℝ := ((I i ∩ I j).card : ℝ)
  have ha (i j) : 0 ≤ a i j := by dsimp [a]; positivity
  have hUnion (i : B) (D E : Finset B) :
      (∑ j ∈ D ∪ E, a i j) ≤ (∑ j ∈ D, a i j) + ∑ j ∈ E, a i j := by
    have he : (∑ j ∈ D ∪ E, a i j) + (∑ j ∈ D ∩ E, a i j) =
        (∑ j ∈ D, a i j) + ∑ j ∈ E, a i j := Finset.sum_union_inter
    linarith [Finset.sum_nonneg (s := D ∩ E) (fun j _ => ha i j)]
  have hFamily (i : B) (F : Finset ℕ) :
      (∑ j ∈ F.biUnion (J i), a i j) ≤ ∑ h ∈ F, ∑ j ∈ J i h, a i j := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert h F hh ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hh]
      exact (hUnion i _ _).trans (add_le_add_right ih _)
  have hRoot (i) (hi : i ∈ R) :
      (∑ j ∈ R.filter (i < ·), a i j) ≤
        (∑ j ∈ residual i, a i j) + M * ∑ h ∈ H, w h := by
    let D := (R.filter (fun j => i < j ∧ (I i ∩ I j).Nonempty))
    have hD : D ⊆ residual i ∪ H.biUnion (J i) := by
      intro j hj
      obtain ⟨hjR, hij, hjne⟩ := Finset.mem_filter.mp hj
      simpa only [Finset.mem_union, Finset.mem_biUnion] using hCover i hi j hjR hij hjne
    have he : (∑ j ∈ R.filter (i < ·), a i j) = ∑ j ∈ D, a i j := by
      simp only [D, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j
      · by_cases hj : (I i ∩ I j).Nonempty
        · simp [hij, hj]
        · have hz := Finset.not_nonempty_iff_eq_empty.mp hj
          simp [hij, a, hz]
      · simp [hij]
    rw [he]
    calc
      _ ≤ ∑ j ∈ residual i ∪ H.biUnion (J i), a i j :=
        Finset.sum_le_sum_of_subset_of_nonneg hD fun j _ _ => ha i j
      _ ≤ (∑ j ∈ residual i, a i j) + ∑ j ∈ H.biUnion (J i), a i j :=
        hUnion i _ _
      _ ≤ (∑ j ∈ residual i, a i j) + ∑ h ∈ H, ∑ j ∈ J i h, a i j :=
        add_le_add_right (hFamily i H) _
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro h hh
        calc
          _ ≤ ∑ _j ∈ J i h, w h := Finset.sum_le_sum (hWeight i hi h hh)
          _ = ((J i h).card : ℝ) * w h := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (hCard i hi h hh) (hw h hh)
  have hsum := Finset.sum_le_sum hRoot
  simpa only [a, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using hsum

/-- The long shells have a summable weight when the inverse-distance exponent
is at least one. -/
theorem long_shell_weights_le (H : Finset ℕ) (d : ℕ) (hd : 1 ≤ d)
    (A : ℝ) (hA : 0 ≤ A) :
    (∑ h ∈ H, A * ((1 : ℝ) / 2) ^ (h * d)) ≤ 2 * A := by
  have hpoint (h : ℕ) : ((1 : ℝ) / 2) ^ (h * d) ≤ ((1 : ℝ) / 2) ^ h := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    simpa using Nat.mul_le_mul_left h hd
  have hsum : (∑ h ∈ H, ((1 : ℝ) / 2) ^ h) ≤ 2 := by
    exact (summable_geometric_two.sum_le_tsum H (fun h _ => by positivity)).trans
      tsum_geometric_two.le
  rw [← Finset.mul_sum]
  calc
    _ ≤ A * (∑ h ∈ H, ((1 : ℝ) / 2) ^ h) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hpoint h) hA
    _ ≤ 2 * A := by simpa only [mul_comm A 2] using mul_le_mul_of_nonneg_left hsum hA

/-- The occupied cylinder labels and their fixed representatives at one level.
Each exact membership piece is assigned whole to a covering cylinder. -/
structure CylinderLevel {X T B : Type*} [MeasurableSpace X] [Fintype T]
    [DecidableEq T] (μ : Measure X) (tubes : T → Set X)
    (m : DyadicIndex (Fintype.card T)) (V : ℝ) where
  occupied : Finset B
  cylinder : B → Set X
  point : B → X
  point_band : ∀ i ∈ occupied, point i ∈ concreteDyadicBand tubes m
  point_cylinder : ∀ i ∈ occupied, point i ∈ cylinder i
  assign : ∀ S : Finset T, ((concreteDyadicBand tubes m) ∩ exactPiece tubes S).Nonempty →
    ∃ i ∈ occupied, concreteDyadicBand tubes m ∩ exactPiece tubes S ⊆ cylinder i
  measurable_cylinder : ∀ i ∈ occupied, MeasurableSet (cylinder i)
  volume_bound : ∀ i ∈ occupied, mass μ (cylinder i) ≤ V

/-- Form the occupied labels by taking the image of the nonempty exact pieces.
Several patterns can have the same label, which receives one representative. -/
noncomputable def CylinderLevel.of_assignment
    {X T B : Type*} [MeasurableSpace X] [Fintype T] [DecidableEq T] [DecidableEq B]
    {μ : Measure X} {tubes : T → Set X} {m V}
    (label : Finset T → B) (cylinder : B → Set X) (fallback : X)
    (hSub : ∀ S : Finset T, (concreteDyadicBand tubes m ∩ exactPiece tubes S).Nonempty →
      concreteDyadicBand tubes m ∩ exactPiece tubes S ⊆ cylinder (label S))
    (hMeas : ∀ S : Finset T, (concreteDyadicBand tubes m ∩ exactPiece tubes S).Nonempty →
      MeasurableSet (cylinder (label S)))
    (hVol : ∀ S : Finset T, (concreteDyadicBand tubes m ∩ exactPiece tubes S).Nonempty →
      mass μ (cylinder (label S)) ≤ V) :
    CylinderLevel (B := B) μ tubes m V := by
  classical
  let piece (S : Finset T) := concreteDyadicBand tubes m ∩ exactPiece tubes S
  let P : Finset (Finset T) := Finset.univ.filter (fun S => (piece S).Nonempty)
  let R := P.image label
  have hOcc (i : B) (hi : i ∈ R) : ∃ x, x ∈ concreteDyadicBand tubes m ∧ x ∈ cylinder i := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hi
    have hne := (Finset.mem_filter.mp hS).2
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx.1, hSub S ⟨x, hx⟩ hx⟩
  let point (i : B) : X := if hi : i ∈ R then (hOcc i hi).choose else fallback
  refine ⟨R, cylinder, point, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simpa only [point, dite_eq_left hi] using (hOcc i hi).choose_spec.1
  · intro i hi
    simpa only [point, dite_eq_left hi] using (hOcc i hi).choose_spec.2
  · intro S hS
    exact ⟨label S, Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩,
      hSub S hS⟩
  · intro i hi
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hi
    exact hMeas S (Finset.mem_filter.mp hS).2
  · intro i hi
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hi
    exact hVol S (Finset.mem_filter.mp hS).2

/-- At short distances the multiplicity band alone bounds the pair weight. -/
theorem CylinderLevel.overlap_card_lt {X T B : Type*} [MeasurableSpace X] [Fintype T]
    [DecidableEq T] {μ : Measure X} {tubes : T → Set X} {m V}
    (s : CylinderLevel (B := B) μ tubes m V) {i j : B} (hi : i ∈ s.occupied) :
    ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ) <
      2 * dyadicScale (Fintype.card T) m := by
  have h := (s.point_band i hi).2
  rw [tubeMultiplicity_eq_count] at h
  refine lt_of_le_of_lt ?_ h
  exact_mod_cast Finset.card_le_card Finset.inter_subset_left

/-- Steps 8 and 9 give an overlap bound from separated shells and the
remaining short-distance pairs. Shell radii and weights may encode both
dyadic ranges in a single finite index set. -/
theorem CylinderLevel.overlap_of_separated_shells
    {k : ℕ} {T B : Type*} [Fintype T] [DecidableEq T] [LinearOrder B]
    {μ : Measure (Kakeya.Space (k + 1))} {tubes : T → Set (Kakeya.Space (k + 1))}
    {m V} (s : CylinderLevel (B := B) μ tubes m V)
    (H : Finset ℕ) (J : B → ℕ → Finset B) (residual : B → Finset B)
    (radius w : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (K : ℝ≥0)
    (hr : ∀ h ∈ H, 0 < radius h) (hw : ∀ h ∈ H, 0 ≤ w h)
    (hNear : ∀ i ∈ s.occupied, ∀ h ∈ H, ∀ j ∈ J i h,
      dist (s.point j) (s.point i) ≤ 2 * radius h)
    (hSep : ∀ i ∈ s.occupied, ∀ h ∈ H, ∀ j ∈ J i h, ∀ l ∈ J i h, j ≠ l →
      c * radius h ≤ dist (s.point j) (s.point l))
    (hCover : ∀ i ∈ s.occupied, ∀ j ∈ s.occupied, i < j →
      (membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).Nonempty →
      j ∈ residual i ∨ ∃ h ∈ H, j ∈ J i h)
    (hWeight : ∀ i ∈ s.occupied, ∀ h ∈ H, ∀ j ∈ J i h,
      ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ) ≤ w h)
    (hBudget :
      (∑ i ∈ s.occupied, ∑ j ∈ residual i,
        ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ)) +
        (s.occupied.card : ℝ) * ((1 + 4 / c) ^ (k + 1) * ∑ h ∈ H, w h) ≤
      (K : ℝ) * (dyadicScale (Fintype.card T) m * s.occupied.card)) :
    GlobalOrderedOverlapBound K s.occupied (membershipPattern tubes ∘ s.point) := by
  have hsum : dyadicScale (Fintype.card T) m * (s.occupied.card : ℝ) ≤
      ∑ i ∈ s.occupied, ((membershipPattern tubes (s.point i)).card : ℝ) := by
    calc
      _ = ∑ _i ∈ s.occupied, dyadicScale (Fintype.card T) m := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i hi => by
        have h := (s.point_band i hi).1
        rw [tubeMultiplicity_eq_count] at h
        exact h
  unfold GlobalOrderedOverlapBound
  exact (overlap_le_of_shells s.occupied (membershipPattern tubes ∘ s.point) H J residual
    _ w hCover (fun i hi h hh => shell_card_le (J i h) s.point (s.point i)
      c (radius h) hc (hr h hh) (hNear i hi h hh) (hSep i hi h hh)) hWeight hw).trans
      (hBudget.trans (mul_le_mul_of_nonneg_left hsum K.coe_nonneg))

theorem CylinderLevel.mass_bound {X T B : Type*} [MeasurableSpace X] [Fintype T]
    [DecidableEq T] {μ : Measure X} [IsFiniteMeasure μ] {tubes : T → Set X}
    {m V} (s : CylinderLevel (B := B) μ tubes m V)
    (hT : ∀ t, MeasurableSet (tubes t)) :
    mass μ (concreteDyadicBand tubes m) ≤ (s.occupied.card : ℝ) * V := by
  classical
  have hcover := mass_le_sum μ (concreteDyadicBand tubes m)
    (fun i : s.occupied => s.cylinder i) (concreteDyadicBand_measurable tubes hT m)
    (fun i => s.measurable_cylinder i i.property) (by
      intro x hx
      have hpiece : x ∈ concreteDyadicBand tubes m ∩
          exactPiece tubes (membershipPattern tubes x) := ⟨hx, rfl⟩
      obtain ⟨i, hi, hsub⟩ := s.assign _ ⟨x, hpiece⟩
      exact ⟨⟨i, hi⟩, hsub hpiece⟩)
  refine hcover.trans ?_
  calc
    _ ≤ ∑ _i : s.occupied, V := Finset.sum_le_sum fun i _ =>
      s.volume_bound i i.property
    _ = _ := by simp

theorem CylinderLevel.level_budget {X T B : Type*} [MeasurableSpace X] [Fintype T]
    [DecidableEq T] [LinearOrder B] {μ : Measure X} [IsFiniteMeasure μ]
    {tubes : T → Set X} {m V} (s : CylinderLevel (B := B) μ tubes m V)
    (a W : ℝ) (K : ℝ≥0) (hV : 0 ≤ V)
    (hT : ∀ t, MeasurableSet (tubes t))
    (hVolume : dyadicScale (Fintype.card T) m ^ a * Fintype.card T * V ≤ W)
    (hOverlap : GlobalOrderedOverlapBound K s.occupied (membershipPattern tubes ∘ s.point)) :
    dyadicScale (Fintype.card T) m ^ (1 + a) * mass μ (concreteDyadicBand tubes m) ≤
      W * (1 + 2 * (K : ℝ)) := by
  let q := dyadicScale (Fintype.card T) m
  have hq : 0 < q := dyadicScale_pos _ _
  have hCount : q * (s.occupied.card : ℝ) ≤ (1 + 2 * (K : ℝ)) * Fintype.card T := by
    calc
      _ = ∑ _i ∈ s.occupied, q := by simp [mul_comm]
      _ ≤ ∑ i ∈ s.occupied, ((membershipPattern tubes (s.point i)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := (s.point_band i hi).1
        rw [tubeMultiplicity_eq_count] at h
        exact h
      _ ≤ _ := incidence_sum_of_global_ordered_overlap K _ _ hOverlap
  change q ^ (1 + a) * _ ≤ _
  rw [Real.rpow_add hq, Real.rpow_one]
  calc
    _ ≤ (q * q ^ a) * ((s.occupied.card : ℝ) * V) :=
      mul_le_mul_of_nonneg_left (s.mass_bound hT) (by positivity)
    _ = (q ^ a * V) * (q * s.occupied.card) := by ring
    _ ≤ (q ^ a * V) * ((1 + 2 * (K : ℝ)) * Fintype.card T) :=
      mul_le_mul_of_nonneg_left hCount (by positivity)
    _ = (q ^ a * Fintype.card T * V) * (1 + 2 * (K : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hVolume (by positivity)

/-- The first band has unit weight and its mass is bounded by the total tube mass. -/
theorem unit_level_budget {X T : Type*} [MeasurableSpace X] [Fintype T]
    (μ : Measure X) [IsFiniteMeasure μ] (tubes : T → Set X)
    (hT : ∀ t, MeasurableSet (tubes t))
    (m : DyadicIndex (Fintype.card T)) (hm : m.val = 0) (a : ℝ) :
    dyadicScale (Fintype.card T) m ^ (1 + a) * mass μ (concreteDyadicBand tubes m) ≤
      ∑ t, mass μ (tubes t) := by
  classical
  simp only [dyadicScale, hm, pow_zero, Real.one_rpow, one_mul]
  apply mass_le_sum μ _ tubes (concreteDyadicBand_measurable tubes hT m) hT
  intro x hx
  by_contra! h
  have he : tubeMultiplicity tubes x = 0 := by
    simp [tubeMultiplicity, chi, h]
  have hlo := hx.1
  rw [he, dyadicScale, hm, pow_zero] at hlo
  norm_num at hlo

/-- The manuscript endpoint uses the cylinder route only above the unit level. -/
theorem logarithmic_squared_norm_of_cylinders
    {X T B : Type*} [MeasurableSpace X] [Fintype T] [DecidableEq T] [LinearOrder B]
    (μ : Measure X) [IsFiniteMeasure μ] (tubes : T → Set X) (n : ℕ) (hn : 2 ≤ n)
    (W : ℝ≥0) (C : ℝ≥0) (V : DyadicIndex (Fintype.card T) → ℝ)
    (hT : ∀ t, MeasurableSet (tubes t))
    (hUnit : ∑ t, mass μ (tubes t) ≤ W)
    (s : ∀ m : DyadicIndex (Fintype.card T), 0 < m.val → CylinderLevel (B := B) μ tubes m (V m))
    (hV : ∀ m, 0 ≤ V m)
    (hVolume : ∀ m, 0 < m.val → dyadicScale (Fintype.card T) m ^
      ((1 : ℝ) / ((n : ℝ) - 1)) * Fintype.card T * V m ≤ W)
    (hOverlap : ∀ m hm, GlobalOrderedOverlapBound
      (C * (Nat.log 2 (Fintype.card T) + 1 : ℕ) : ℝ≥0)
      (s m hm).occupied (membershipPattern tubes ∘ (s m hm).point)) :
    let p : ℝ := (n : ℝ) / ((n : ℝ) - 1)
    (∫ x, tubeMultiplicity tubes x ^ p ∂μ) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ((2 : ℝ) ^ p * ((W : ℝ) * (1 + 2 * (C : ℝ))) *
        ((Nat.log 2 (Fintype.card T) + 1 : ℕ) : ℝ) ^ 2) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
  let L : ℝ := ((Nat.log 2 (Fintype.card T) + 1 : ℕ) : ℝ)
  have hL : 1 ≤ L := by dsimp [L]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  let K : ℝ≥0 := C * (Nat.log 2 (Fintype.card T) + 1 : ℕ)
  have hK : (K : ℝ) = (C : ℝ) * L := by simp [K, L]
  have h := Kakeya.Eighty9.logarithmic_norm_from_level_budgets μ tubes n hn
    ((W : ℝ) * (1 + 2 * (K : ℝ))) hT (by
      intro m
      by_cases hm : 0 < m.val
      · exact (s m hm).level_budget _ W K (hV m) hT (hVolume m hm) (hOverlap m hm)
      · refine (unit_level_budget μ tubes hT m (by omega) _).trans (hUnit.trans ?_)
        nlinarith [W.coe_nonneg, K.coe_nonneg, mul_nonneg W.coe_nonneg K.coe_nonneg])
  refine h.trans (Real.rpow_le_rpow (by positivity) ?_ ?_)
  · rw [hK]
    change (2 : ℝ) ^ _ * ((W : ℝ) * (1 + 2 * ((C : ℝ) * L))) * L ≤ _
    calc
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1)) *
          ((W : ℝ) * ((1 + 2 * (C : ℝ)) * L)) * L := by
        gcongr
        linarith
      _ = _ := by ring
  · have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (by linarith) (by linarith)

end Kakeya.Ninety152
