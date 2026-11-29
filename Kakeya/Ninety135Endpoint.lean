module

public import Kakeya.Ninety109IntersectingParent

@[expose] public section

namespace Kakeya.Ninety109

open MeasureTheory Kakeya.Eighty4 Kakeya.Ninety21
open scoped NNReal

private theorem overlap_constant_nonneg (d : ℕ) : 0 ≤ overlapConstant d := by
  unfold overlapConstant
  have hseries : 0 ≤ ∑' k : ℕ, ((k : ℝ) ^ (d + 1))⁻¹ :=
    tsum_nonneg (fun _ => by positivity)
  positivity

open Classical in
/-- The fixed-parent estimate also allows empty pieces. -/
theorem fixed_parent_overlap_of_subset {d : ℕ} (hd : 1 ≤ d)
    {T L : Type*} [Fintype T] [DecidableEq L]
    (p v : T → Space (d + 2)) (b : T) (δ ρ : ℝ)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hρ1 : ρ ≤ 1)
    (hu : ∀ i, ‖v i‖ = 1) (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    (J : Finset L) (center : L → Space (d + 2)) (P : L → Set (Space (d + 2)))
    (hball : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      Disjoint (Metric.ball (center i) ρ) (Metric.ball (center j) ρ))
    (hP : ∀ r ∈ J, P r ⊆ unitTube (p b) (v b) δ ∩ Metric.ball (center r) (3 * ρ))
    (s : L) (hs : s ∈ J) :
    let I := incidence (fun i => unitTube (p i) (v i) δ) P
    ∑ r ∈ J.erase s, ((I r ∩ I s).card : ℝ) ≤
      overlapConstant d * ((I s).card + (ρ ^ (d + 1))⁻¹) := by
  classical
  dsimp only
  let I := incidence (fun i => unitTube (p i) (v i) δ) P
  have hempty (r : L) (hr : ¬ (P r).Nonempty) : I r = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨x, _, hx⟩ := (Finset.mem_filter.mp hi).2
    exact hr ⟨x, hx⟩
  change ∑ r ∈ J.erase s, ((I r ∩ I s).card : ℝ) ≤ _
  by_cases hne : (P s).Nonempty
  · let J' := J.filter fun r => (P r).Nonempty
    have hsub : J' ⊆ J := Finset.filter_subset _ _
    have he : (J.erase s).filter (fun r => (P r).Nonempty) = J'.erase s := by
      ext r
      simp [J', and_assoc]
    have hsum : (∑ r ∈ J.erase s, ((I r ∩ I s).card : ℝ)) =
        ∑ r ∈ J'.erase s, ((I r ∩ I s).card : ℝ) := by
      rw [← he, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : (P r).Nonempty <;> simp [hr, hempty]
    rw [hsum]
    exact fixed_parent_overlap hd p v b δ ρ hδ hδρ hρ1 hu hsep J' center P
      (fun i hi j hj => hball i (hsub hi) j (hsub hj))
      (fun r hr => (Finset.mem_filter.mp hr).2)
      (fun r hr => hP r (hsub hr)) s (Finset.mem_filter.mpr ⟨hs, hne⟩)
  · rw [hempty s hne]
    simp only [Finset.inter_empty, Finset.card_empty, Nat.cast_zero, Finset.sum_const_zero]
    apply mul_nonneg (overlap_constant_nonneg d)
    exact add_nonneg (by positivity) (inv_nonneg.mpr (pow_nonneg (hδ.le.trans hδρ) _))

/-- The scale conversion in fixed-parent overlap only needs the incidence lower bound. -/
theorem fixed_parent_overlap_scale_bound {d : ℕ} (C q ρ a S : ℝ)
    (hq : 0 < q) (hC : 0 ≤ C)
    (hscale : ρ = C * q ^ (-(1 : ℝ) / (d + 1))) (ha : q ≤ a)
    (hS : S ≤ overlapConstant d * (a + (ρ ^ (d + 1))⁻¹)) :
    S ≤ dyadicOverlapConstant d C * a := by
  have hsize : (ρ ^ (d + 1))⁻¹ = (C ^ (d + 1))⁻¹ * q := by
    rw [hscale, mul_pow, ← Real.rpow_mul_natCast hq.le]
    have he : (-(1 : ℝ) / (d + 1)) * ((d + 1 : ℕ) : ℝ) = -1 := by
      push_cast
      field_simp
    rw [he, Real.rpow_neg_one, mul_inv, inv_inv]
  have hconst := overlap_constant_nonneg d
  apply hS.trans
  rw [dyadicOverlapConstant, hsize, mul_assoc, add_mul, one_mul]
  gcongr <;> positivity

theorem levelIncidentSet_eq_inter_degreeLevelSet {T L : Type*} [Fintype T]
    [DecidableEq T] (R : Finset L) (I : L → Finset T) (i : L) (k : ℕ) :
    levelIncidentSet R I i k = I i ∩ degreeLevelSet R I k := by
  ext ℓ
  simp [levelIncidentSet, degreeLevelSet]

/-- Twice the ordered overlap equals the sum of the threshold-restricted incidences. -/
theorem twice_orderedTail_sum_eq_levelIncident_sum {T L : Type*} [Fintype T]
    [DecidableEq T] [LinearOrder L] (R : Finset L) (I : L → Finset T) :
    2 * (∑ k ∈ Finset.Icc 2 R.card, ∑ i ∈ R, (orderedTail R I i k).card) =
      ∑ i ∈ R, ∑ k ∈ Finset.Icc 2 R.card, (levelIncidentSet R I i k).card := by
  rw [orderedTail_sum_eq_sum_choose_degrees, Finset.mul_sum, Finset.sum_comm]
  simp_rw [← sum_levelRestrictedDegree_eq_sum_levelIncident_card]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ℓ _
  let n := (incidentLabels R I ℓ).card
  have hn : n ≤ R.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hfilter : (Finset.Icc 2 R.card).filter (fun k => k ≤ n) = Finset.Icc 2 n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  change 2 * n.choose 2 = ∑ k ∈ Finset.Icc 2 R.card, if k ≤ n then n else 0
  rw [← Finset.sum_filter, hfilter]
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hchoose (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
    cases m with
    | zero => simp
    | succ m => simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq m 1).symm
  rw [hchoose, show n + 1 - 2 = n - 1 by omega, Nat.mul_comm n]
  rfl

/-- The single remaining incidence estimate at the large dyadic levels. -/
noncomputable def TubeFamily.LevelIncidentSumBound {T : Type*} [Fintype T] [Nonempty T]
    {d : ℕ} {A : ℝ≥0} (f : TubeFamily T d A) : Prop := by
  classical
  exact ∀ m, 8 ≤ dyadicScale (Fintype.card T) m →
    (f.candidates f.supportVolume).radius m ≤ 1 →
    let Label := PaperRegularLabel f.supportVolume f.tube (d + 2) f.pieces m
    let R := (Finset.univ : Finset Label)
    let I := incidence f.tube (fun i : Label => f.pieces.retainedPiece m (Sum.inr i.val))
    ∀ i ∈ R, (∑ k ∈ Finset.Icc 2 R.card, (levelIncidentSet R I i k).card) ≤ (I i).card

theorem TubeFamily.globalTailSumBound_of_levelIncidentSumBound {T : Type*}
    [Fintype T] [Nonempty T] {d : ℕ} {A : ℝ≥0} (f : TubeFamily T d A)
    (h : f.LevelIncidentSumBound) : f.GlobalTailSumBound (tailOverlapConstant d 0) := by
  classical
  intro m hq hr
  let := f.regularOrder m
  let Label := PaperRegularLabel f.supportVolume f.tube (d + 2) f.pieces m
  let R := (Finset.univ : Finset Label)
  let I := incidence f.tube (fun i : Label => f.pieces.retainedPiece m (Sum.inr i.val))
  have hs := twice_orderedTail_sum_eq_levelIncident_sum R I
  have hb : (∑ i ∈ R, ∑ k ∈ Finset.Icc 2 R.card, (levelIncidentSet R I i k).card) ≤
      ∑ i ∈ R, (I i).card :=
    Finset.sum_le_sum (h m hq hr)
  have hc : (∑ k ∈ Finset.Icc 2 R.card, ∑ i ∈ R, ((orderedTail R I i k).card : ℝ)) ≤
      ∑ i ∈ R, ((I i).card : ℝ) := by
    have hnat : (∑ k ∈ Finset.Icc 2 R.card, ∑ i ∈ R, (orderedTail R I i k).card) ≤
        ∑ i ∈ R, (I i).card := by
      rw [← hs] at hb
      omega
    exact_mod_cast hnat
  have hthreshold : 1 ≤ multipleThreshold d := by
    unfold multipleThreshold binCapacity
    have hp : 0 < (11 : ℕ) ^ (d + 2) := by positivity
    omega
  have hconstant : (1 : ℝ) ≤ (tailOverlapConstant d 0 : ℝ) := by
    change (1 : ℝ) ≤ (multipleThreshold d : ℝ) +
      ((0 : ℝ≥0) : ℝ) * ∑' k : ℕ, ((k : ℝ) ^ (d + 1))⁻¹
    rw [NNReal.coe_zero, zero_mul, add_zero]
    exact_mod_cast hthreshold
  change _ ≤ (tailOverlapConstant d 0 : ℝ) * ∑ i ∈ R, ((I i).card : ℝ)
  exact hc.trans (le_mul_of_one_le_left
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hconstant)

/-- The logarithmic endpoint conditional on the per-label degree-threshold sum. -/
theorem TubeFamily.logarithmic_norm_bound_of_levelIncidentSumBound {T : Type*}
    [Fintype T] [Nonempty T] {d : ℕ} {A : ℝ≥0} (f : TubeFamily T d A)
    (hd : 1 ≤ d) (hN : 2 ≤ Fintype.card T) (h : f.LevelIncidentSumBound) :
    let p := ((d + 2 : ℕ) : ℝ) / (((d + 2 : ℕ) : ℝ) - 1)
    (∫ x, tubeMultiplicity f.tube x ^ p) ^ p⁻¹ ≤
      (2 ^ p * levelConstant d A 0 * (2 / Real.log 2)) ^ p⁻¹ *
        (Real.log (Fintype.card T)) ^ p⁻¹ :=
  f.logarithmic_norm_bound_of_globalTailSumBound hd hN
    (f.globalTailSumBound_of_levelIncidentSumBound h)

end Kakeya.Ninety109
