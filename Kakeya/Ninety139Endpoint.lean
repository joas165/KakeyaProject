module

public import Kakeya.Ninety109Endpoint
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace Kakeya.Ninety109

open MeasureTheory Kakeya.Eighty4 Kakeya.Ninety21
open scoped NNReal

/-- The truncated distance formula, indexed by the finite set of ordered pairs
whose distances already satisfy the lower cutoff. -/
theorem truncated_distance_sum {P : Type*} (pairs : Finset P) (D : P → ℝ)
    (n ρ : ℝ) (hn : 1 < n) (hρ : 0 < ρ) (hD : ∀ p ∈ pairs, ρ ≤ D p) :
    ∑ p ∈ pairs, D p ^ (1 - n) =
      (n - 1) * ∫ t in Set.Ioi ρ,
        ((pairs.filter fun p => D p < t).card : ℝ) * t ^ (-n) := by
  classical
  let kernel (p : P) := (Set.Ioi (D p)).indicator (fun t : ℝ => t ^ (-n))
  have hkernel (p : P) : IntegrableOn (kernel p) (Set.Ioi ρ) :=
    ((integrableOn_Ioi_rpow_of_lt (a := -n) (by linarith) hρ).indicator
      measurableSet_Ioi)
  have hcount (t : ℝ) :
      ((pairs.filter fun p => D p < t).card : ℝ) * t ^ (-n) =
        ∑ p ∈ pairs, kernel p t := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    rfl
  simp_rw [hcount]
  rw [integral_finsetSum pairs (fun p _ => hkernel p), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [show (∫ t in Set.Ioi ρ, kernel p t) = ∫ t in Set.Ioi (D p), t ^ (-n) by
    dsimp only [kernel]
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (hD p hp))]]
  rw [integral_Ioi_rpow_of_lt (by linarith : -n < -1) (hρ.trans_le (hD p hp)),
    show -n + 1 = 1 - n by ring]
  field_simp [show 1 - n ≠ 0 by linarith] <;> ring

/-- Integrate the packing bound up to a finite scale and the total pair-count
bound above that scale. -/
theorem truncated_distance_integral_le {P : Type*} (pairs : Finset P) (D : P → ℝ)
    (n ρ u M : ℝ) (hn : 1 < n) (hρ : 0 < ρ) (hu : ρ ≤ u) (hM : 0 ≤ M)
    (hcount : ∀ t ∈ Set.Ioc ρ u, ((pairs.filter fun p => D p < t).card : ℝ) ≤
      M * t ^ (n - 1))
    (htotal : (pairs.card : ℝ) ≤ M * u ^ (n - 1)) :
    (n - 1) * (∫ t in Set.Ioi ρ, ((pairs.filter fun p => D p < t).card : ℝ) *
      t ^ (-n)) ≤ M * ((n - 1) * Real.log (u / ρ) + 1) := by
  classical
  let F (t : ℝ) := ((pairs.filter fun p => D p < t).card : ℝ) * t ^ (-n)
  have hup := hρ.trans_le hu
  have hF : IntegrableOn F (Set.Ioi ρ) := by
    have hpow := integrableOn_Ioi_rpow_of_lt (a := -n) (by linarith) hρ
    have he (t : ℝ) : F t =
        ∑ p ∈ pairs, (Set.Ioi (D p)).indicator (fun s : ℝ => s ^ (-n)) t := by
      dsimp [F]
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      rfl
    rw [show F = fun t => ∑ p ∈ pairs,
      (Set.Ioi (D p)).indicator (fun s : ℝ => s ^ (-n)) t from funext he]
    exact integrable_finsetSum _ (fun p _ => hpow.indicator measurableSet_Ioi)
  have hloc : IntegrableOn F (Set.Ioc ρ u) :=
    hF.mono_set (fun _ ht => ht.1)
  have htail : IntegrableOn F (Set.Ioi u) := hF.mono_set (Set.Ioi_subset_Ioi hu)
  have hnear :
      (∫ t in Set.Ioc ρ u, F t) ≤ M * Real.log (u / ρ) := by
    have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc ρ u) :=
      continuousOn_id.inv₀ (fun _ ht => (hρ.trans_le ht.1).ne')
    have hi := hc.intervalIntegrable_of_Icc (μ := volume) hu
    rw [← integral_inv_of_pos hρ hup, intervalIntegral.integral_of_le hu,
      ← integral_const_mul]
    apply setIntegral_mono_on hloc ((hi.1).const_mul M) measurableSet_Ioc
    intro t ht
    have htpos : 0 < t := hρ.trans ht.1
    calc
      F t ≤ (M * t ^ (n - 1)) * t ^ (-n) :=
        mul_le_mul_of_nonneg_right (hcount t ht) (by positivity)
      _ = M * t⁻¹ := by
        rw [mul_assoc, ← Real.rpow_add htpos, show n - 1 + -n = -1 by ring,
          Real.rpow_neg_one]
  have hfar :
      (∫ t in Set.Ioi u, F t) ≤ M / (n - 1) := by
    calc
      _ ≤ ∫ t in Set.Ioi u, (M * u ^ (n - 1)) * t ^ (-n) := by
        apply setIntegral_mono_on htail
          ((integrableOn_Ioi_rpow_of_lt (a := -n) (by linarith) hup).const_mul _)
          measurableSet_Ioi
        intro t ht
        exact mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans htotal)
          (Real.rpow_nonneg (hup.trans ht).le _)
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -n < -1) hup,
          show -n + 1 = -(n - 1) by ring, neg_div_neg_eq, ← mul_div_assoc,
          mul_assoc, ← Real.rpow_add hup,
          add_neg_cancel, Real.rpow_zero, mul_one]
  change (n - 1) * (∫ t in Set.Ioi ρ, F t) ≤ _
  rw [← Set.Ioc_union_Ioi_eq_Ioi hu,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hloc htail]
  calc
    _ ≤ (n - 1) * (M * Real.log (u / ρ) + M / (n - 1)) :=
      mul_le_mul_of_nonneg_left (add_le_add hnear hfar) (by linarith)
    _ = _ := by field_simp [show n - 1 ≠ 0 by linarith] <;> ring

/-- When distinct pieces are separated by the cutoff, the close-pair sum vanishes. -/
theorem close_ordered_pairs_eq_empty {L : Type*} [LinearOrder L]
    (R : Finset L) (D : L × L → ℝ) (ρ : ℝ)
    (hsep : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → ρ ≤ D (i, j)) :
    ((R ×ˢ R).filter fun p => p.1 < p.2).filter (fun p => ¬ ρ ≤ D p) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨i, j⟩ hp
  obtain ⟨hp, hclose⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hp
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
  exact hclose (hsep i hi j hj hlt.ne)

/-- Counting by transverse centers, as in the disjoint-cylinder argument.
Each distance below (t) must admit two hits with transverse separation below (t). -/
theorem truncated_pair_count_le {L : Type*} [LinearOrder L] {d : ℕ}
    (R : Finset L) (D : L × L → ℝ) (center : L → Space (d + 1))
    (P : L → Set (Space (d + 1))) (ρ t : ℝ) (hρ : 0 < ρ) (ht : ρ ≤ t)
    (hsep : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → 2 * ρ ≤ dist (center i) (center j))
    (hP : ∀ i ∈ R, P i ⊆ Metric.ball (center i) (3 * ρ))
    (hhit : ∀ i ∈ R, ∀ j ∈ R, D (i, j) < t →
      ∃ x ∈ P i, ∃ y ∈ P j, dist x y < t) :
    ((((R ×ˢ R).filter fun p => p.1 < p.2).filter
      (fun p => ρ ≤ D p)).filter fun p => D p < t).card ≤
        (R.card : ℝ) * (8 * t / ρ) ^ (d + 1) := by
  classical
  let J (i : L) := R.filter fun j => i < j ∧ ρ ≤ D (i, j) ∧ D (i, j) < t
  have hcard (i) (hi : i ∈ R) : ((J i).card : ℝ) ≤ (8 * t / ρ) ^ (d + 1) := by
    have hp := finite_euclidean_projected_packing (fun j => center j - center i) (J i)
      (2 * ρ) (t + 6 * ρ) (by positivity) (by linarith)
      (by
        intro j hj k hk hjk
        simpa only [dist_sub_right] using
          hsep j (Finset.mem_filter.mp hj).1 k (Finset.mem_filter.mp hk).1 hjk)
      (by
        intro j hj
        obtain ⟨hjR, _, _, hjt⟩ := Finset.mem_filter.mp hj
        obtain ⟨x, hx, y, hy, hxy⟩ := hhit i hi j hjR hjt
        have hx' := Metric.mem_ball.mp (hP i hi hx)
        have hy' := Metric.mem_ball.mp (hP j hjR hy)
        rw [← dist_eq_norm, dist_comm (center j) (center i)]
        linarith [dist_triangle (center i) x (center j), dist_triangle x y (center j),
          dist_comm (center i) x])
    apply hp.trans
    have hrad : 0 ≤ t + 6 * ρ := by linarith
    apply pow_le_pow_left₀ (by positivity)
    apply (le_div_iff₀ hρ).2
    have he : (1 + 2 * (t + 6 * ρ) / (2 * ρ)) * ρ = t + 7 * ρ := by
      field_simp [hρ.ne']
      <;> ring
    rw [he]
    linarith
  have he :
      (((R ×ˢ R).filter fun p => p.1 < p.2).filter
        (fun p => ρ ≤ D p)).filter (fun p => D p < t) =
      (R.sigma J).image (fun p => (p.1, p.2)) := by
    ext p
    rcases p with ⟨i, j⟩
    simp [J, Finset.mem_product, and_assoc, and_left_comm, and_comm]
  rw [he]
  calc
    _ ≤ ((R.sigma J).card : ℝ) := by exact_mod_cast Finset.card_image_le
    _ = ∑ i ∈ R, ((J i).card : ℝ) := by rw [Finset.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _i ∈ R, (8 * t / ρ) ^ (d + 1) := Finset.sum_le_sum hcard
    _ = _ := by simp

/-- Split the overlap sum at the distance cutoff. Separation rules out close pairs,
and the far pairs use the integrated counting estimate. -/
theorem globalOrderedOverlapBound_of_distance_split {T L : Type*}
    [DecidableEq T] [LinearOrder L] (R : Finset L) (I : L → Finset T)
    (D : L × L → ℝ) (n ρ : ℝ) (hn : 1 < n) (hρ : 0 < ρ)
    (far : ℝ) (C : ℝ≥0)
    (hsep : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → ρ ≤ D (i, j))
    (hfar : ∀ p ∈ R ×ˢ R, p.1 < p.2 → ρ ≤ D p →
      ((I p.1 ∩ I p.2).card : ℝ) ≤ C * D p ^ (1 - n))
    (hintegral : (C : ℝ) * ((n - 1) * ∫ t in Set.Ioi ρ,
        ((((R ×ˢ R).filter fun p => p.1 < p.2).filter
          (fun p => ρ ≤ D p)).filter fun p => D p < t).card * t ^ (-n)) ≤
      far * ∑ i ∈ R, ((I i).card : ℝ)) :
    GlobalOrderedOverlapBound far R I := by
  classical
  let S := (R ×ˢ R).filter fun p => p.1 < p.2
  let w (p : L × L) := ((I p.1 ∩ I p.2).card : ℝ)
  have hcut (p) (hp : p ∈ S.filter fun p => ρ ≤ D p) : ρ ≤ D p :=
    (Finset.mem_filter.mp hp).2
  have hf : ∑ p ∈ S.filter (fun p => ρ ≤ D p), w p ≤
      far * ∑ i ∈ R, ((I i).card : ℝ) := by
    calc
      _ ≤ ∑ p ∈ S.filter (fun p => ρ ≤ D p), (C : ℝ) * D p ^ (1 - n) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
        exact hfar p hmem hlt (hcut p hp)
      _ = (C : ℝ) * ∑ p ∈ S.filter (fun p => ρ ≤ D p), D p ^ (1 - n) :=
        (Finset.mul_sum ..).symm
      _ ≤ _ := by
        rw [truncated_distance_sum _ D n ρ hn hρ hcut]
        exact hintegral
  unfold GlobalOrderedOverlapBound
  rw [show (∑ i ∈ R, ∑ j ∈ R.filter (fun j => i < j), ((I i ∩ I j).card : ℝ)) =
      ∑ p ∈ S, w p by
    simp only [S, Finset.sum_filter, Finset.sum_product, w]]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => ρ ≤ D p),
    show S.filter (fun p => ¬ ρ ≤ D p) = ∅ from close_ordered_pairs_eq_empty R D ρ hsep,
    Finset.sum_empty, add_zero]
  exact hf

open Classical in
/-- Simultaneous hits on a common parent give distance decay in the range
where the angular cap estimate applies. -/
private theorem TubeFamily.two_piece_cap_bound_of_common_parent {T L : Type*}
    [Fintype T] {d : ℕ} {A : ℝ≥0} (f : TubeFamily T d A)
    (b : T) (P : L → Set (Space (d + 2))) (i j : L)
    (D : ℝ) (hD : 0 < D) (hD3 : D ≤ 3) (hlarge : 32 * f.δ ≤ D)
    (hdist : ∀ x ∈ P i, ∀ y ∈ P j, D ≤ dist x y)
    (hhit : ∀ ℓ ∈ incidence f.tube P i ∩ incidence f.tube P j,
      ∃ x ∈ P i, ∃ y ∈ P j,
        x ∈ f.tube b ∧ x ∈ f.tube ℓ ∧ y ∈ f.tube b ∧ y ∈ f.tube ℓ) :
    ((incidence f.tube P i ∩ incidence f.tube P j).card : ℝ) ≤
      2 * (67 / D) ^ (d + 1) := by
  let θ := 16 * f.δ / D
  have hδ := f.positive
  have hθ : 0 < θ := div_pos (by positivity) hD
  have hhalf : θ ≤ 1 / 2 := by
    apply (div_le_iff₀ hD).mpr
    linarith
  have hsub : incidence f.tube P i ∩ incidence f.tube P j ⊆
      nonTransverseDirectionIndices f.direction θ b := by
    intro ℓ hℓ
    obtain ⟨x, hx, y, hy, hxb, hxℓ, hyb, hyℓ⟩ := hhit ℓ hℓ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun htrans => ?_⟩
    have hxy := two_transverse_tubes_ball_center_diameter (f.center b) (f.center ℓ)
      (f.direction b) (f.direction ℓ) x y f.δ f.δ θ hθ le_rfl (f.unit b) htrans
      ⟨x, Metric.mem_ball_self hδ, hxb⟩ ⟨x, Metric.mem_ball_self hδ, hxℓ⟩
      ⟨y, Metric.mem_ball_self hδ, hyb⟩ ⟨y, Metric.mem_ball_self hδ, hyℓ⟩
    have he : (4 + 8 / θ) * f.δ = 4 * f.δ + D / 2 := by
      dsimp [θ]
      field_simp [hD.ne', hδ.ne']
      <;> ring
    rw [he] at hxy
    linarith [hdist x hx y hy]
  have hbase : 1 + 4 * θ / f.δ ≤ 67 / D := by
    dsimp [θ]
    have he : 4 * (16 * f.δ / D) / f.δ = 64 / D := by
      field_simp [hD.ne', hδ.ne']
      <;> ring
    rw [he]
    apply (le_div_iff₀ hD).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hD.ne']
    linarith
  calc
    _ ≤ ((nonTransverseDirectionIndices f.direction θ b).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ 2 * (1 + 4 * θ / f.δ) ^ (d + 1) :=
      original_unit_directions_quantitative_cap_card f.direction f.δ θ hδ hθ
        hhalf f.unit f.separated b
    _ ≤ _ := by gcongr

open Classical in
/-- The distance-decay bound for shared incidences with common-parent hits. -/
theorem TubeFamily.two_piece_overlap_of_common_parent {T L : Type*}
    [Fintype T] {d : ℕ} {A : ℝ≥0} (f : TubeFamily T d A)
    (b : T) (P : L → Set (Space (d + 2))) (i j : L)
    (D : ℝ) (hD : 0 < D) (hD3 : D ≤ 3)
    (hdist : ∀ x ∈ P i, ∀ y ∈ P j, D ≤ dist x y)
    (hhit : ∀ ℓ ∈ incidence f.tube P i ∩ incidence f.tube P j,
      ∃ x ∈ P i, ∃ y ∈ P j,
        x ∈ f.tube b ∧ x ∈ f.tube ℓ ∧ y ∈ f.tube b ∧ y ∈ f.tube ℓ) :
    ((incidence f.tube P i ∩ incidence f.tube P j).card : ℝ) ≤
      (2 * 67 ^ (d + 1) + (32 * (A : ℝ)) ^ (d + 1)) *
        D ^ (1 - ((d + 2 : ℕ) : ℝ)) := by
  have hexp : 1 - ((d + 2 : ℕ) : ℝ) = -((d + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_neg hD.le, Real.rpow_natCast, ← div_eq_mul_inv]
  by_cases hlarge : 32 * f.δ ≤ D
  · refine (f.two_piece_cap_bound_of_common_parent b P i j D hD hD3 hlarge hdist hhit).trans ?_
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hcard : ((incidence f.tube P i ∩ incidence f.tube P j).card : ℝ) ≤
        Fintype.card T := by exact_mod_cast Finset.card_le_univ _
    have hδ := f.positive
    apply (le_div_iff₀ (pow_pos hD _)).mpr
    calc
      _ ≤ (Fintype.card T : ℝ) * (32 * f.δ) ^ (d + 1) :=
        mul_le_mul hcard (pow_le_pow_left₀ hD.le (le_of_not_ge hlarge) _)
          (by positivity) (Nat.cast_nonneg _)
      _ = 32 ^ (d + 1) * ((Fintype.card T : ℝ) * f.δ ^ (d + 1)) := by rw [mul_pow]; ring
      _ ≤ 32 ^ (d + 1) * (A : ℝ) ^ (d + 1) :=
        mul_le_mul_of_nonneg_left f.normalization (by positivity)
      _ ≤ _ := by rw [← mul_pow]; exact le_add_of_nonneg_left (by positivity)

/-- A logarithmic overlap loss per level gives the manuscript's squared
logarithmic loss in the moment estimate. -/
theorem TubeFamily.logarithmic_squared_norm_bound_of_orderedOverlap {T : Type*}
    [Fintype T] [Nonempty T] {d : ℕ} {A : ℝ≥0} (f : TubeFamily T d A)
    (hd : 1 ≤ d) (hN : 2 ≤ Fintype.card T) (K : ℝ≥0)
    (happ : f.OrderedOverlapApplication
      (tailOverlapConstant d (K * ⟨Real.log (Fintype.card T) / Real.log 2,
        div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg (by norm_num))⟩))) :
    let p := ((d + 2 : ℕ) : ℝ) / (((d + 2 : ℕ) : ℝ) - 1)
    (∫ x, tubeMultiplicity f.tube x ^ p) ^ p⁻¹ ≤
      (2 ^ p * levelConstant d A K * (2 / (Real.log 2)^2)) ^ p⁻¹ *
        (Real.log (Fintype.card T)) ^ (2 * p⁻¹) := by
  let N := Fintype.card T
  let p := ((d + 2 : ℕ) : ℝ) / (((d + 2 : ℕ) : ℝ) - 1)
  let s : ℝ≥0 := ⟨Real.log N / Real.log 2,
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg (by norm_num))⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hs : (1 : ℝ) ≤ s := by
    change 1 ≤ Real.log N / Real.log 2
    apply (le_div_iff₀ hlog).2
    simpa using hlogN
  have hseries : 0 ≤ ∑' k : ℕ, ((k : ℝ) ^ (d + 1))⁻¹ :=
    tsum_nonneg fun _ => by positivity
  have hfactor : 0 ≤ (1 / (1 - Real.exp (-1))) * volumeCoefficient d := by
    have he : 0 < 1 - Real.exp (-1) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hv : 0 ≤ tripleRadiusTransverseCoefficient d := ENNReal.toReal_nonneg
    unfold volumeCoefficient
    positivity
  have hdyadic : 0 ≤ dyadicOverlapConstant d A := by
    unfold dyadicOverlapConstant overlapConstant
    positivity
  have hlarge : largeLevelConstant d A (K * s) ≤ largeLevelConstant d A K * s := by
    unfold largeLevelConstant
    simp only [tailOverlapConstant, NNReal.coe_mul]
    have hcore : 7 + 2 * ((multipleThreshold d : ℝ) + (K : ℝ) * (s : ℝ) *
        ∑' k : ℕ, ((k : ℝ) ^ (d + 1))⁻¹) + 8 * dyadicOverlapConstant d A ≤
        (7 + 2 * ((multipleThreshold d : ℝ) + (K : ℝ) *
          ∑' k : ℕ, ((k : ℝ) ^ (d + 1))⁻¹) + 8 * dyadicOverlapConstant d A) * s := by
      have hb : 0 ≤ 7 + 2 * (multipleThreshold d : ℝ) + 8 * dyadicOverlapConstant d A := by
        positivity
      nlinarith [mul_nonneg hb (sub_nonneg.mpr hs)]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcore hfactor) (by positivity))
        (by positivity)
      _ = _ := by
        change _ = (1 / (1 - Real.exp (-1))) * volumeCoefficient d *
          (7 + 2 * ((multipleThreshold d : ℝ) + (K : ℝ) *
            ∑' k : ℕ, ((k : ℝ) ^ (d + 1))⁻¹) + 8 * dyadicOverlapConstant d A) *
          (A : ℝ) ^ (d + 1) * A * (s : ℝ)
        ring
  have hlevel : levelConstant d A (K * s) ≤ levelConstant d A K * s := by
    unfold levelConstant
    apply max_le
    · exact hlarge.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) s.coe_nonneg)
    · have hω : 0 ≤ tripleRadiusTransverseCoefficient d := ENNReal.toReal_nonneg
      exact (le_mul_of_one_le_right (by positivity) hs).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) s.coe_nonneg)
  have hpow : 0 ≤ p⁻¹ := by
    have hden : 0 < (((d + 2 : ℕ) : ℝ) - 1) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
    exact inv_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) hden.le)
  have hC : 0 ≤ levelConstant d A K := by
    apply le_trans _ (le_max_right _ _)
    have hω : 0 ≤ tripleRadiusTransverseCoefficient d := ENNReal.toReal_nonneg
    positivity
  apply (f.logarithmic_norm_bound_of_orderedOverlap hd hN happ).trans
  change (2 ^ p * levelConstant d A (K * s) * (2 / Real.log 2)) ^ p⁻¹ * _ ≤ _
  have hm := Real.rpow_le_rpow (by
      have hω : 0 ≤ tripleRadiusTransverseCoefficient d := ENNReal.toReal_nonneg
      have : 0 ≤ levelConstant d A (K * s) := (by
        apply le_trans _ (le_max_right _ _)
        positivity)
      positivity : 0 ≤ (2 : ℝ) ^ p * levelConstant d A (K * s) * (2 / Real.log 2))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlevel (by positivity))
      (by positivity : 0 ≤ 2 / Real.log 2)) hpow
  refine (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (Real.log_natCast_nonneg N) _)).trans_eq ?_
  have he : (2 : ℝ) ^ p * (levelConstant d A K * (s : ℝ)) * (2 / Real.log 2) =
      (2 ^ p * levelConstant d A K * (2 / (Real.log 2)^2)) * Real.log N := by
    change _ * (levelConstant d A K * (Real.log N / Real.log 2)) * _ = _
    field_simp [hlog.ne'] <;> ring
  rw [he, Real.mul_rpow (by positivity) (Real.log_natCast_nonneg N), mul_assoc,
    ← Real.rpow_add (hlog.trans_le hlogN), ← two_mul]

open Classical in
/-- Apply the distance split at every large dyadic level, with the geometric
estimates supplied at the regular retained pieces. -/
theorem TubeFamily.logarithmic_squared_norm_bound_of_distance_split {T : Type*}
    [Fintype T] [Nonempty T] {d : ℕ} {A : ℝ≥0} (f : TubeFamily T d A)
    (hd : 1 ≤ d) (hN : 2 ≤ Fintype.card T) (K : ℝ≥0)
    (hlevels : ∀ m, 8 ≤ dyadicScale (Fintype.card T) m →
      (f.candidates f.supportVolume).radius m ≤ 1 → by
        classical
        letI := f.regularOrder m
        let L := PaperRegularLabel f.supportVolume f.tube (d + 2) f.pieces m
        let R : Finset L := Finset.univ
        let I := incidence f.tube (fun i : L => f.pieces.retainedPiece m (Sum.inr i.val))
        let S := (R ×ˢ R).filter fun p => p.1 < p.2
        let n : ℝ := ((d + 2 : ℕ) : ℝ)
        exact ∃ (D : L × L → ℝ) (ρ u : ℝ) (C M : ℝ≥0),
          0 < ρ ∧ ρ ≤ u ∧
          (∀ i ∈ R, ∀ j ∈ R, i ≠ j → ρ ≤ D (i, j)) ∧
          (∀ p ∈ S, ρ ≤ D p → ((I p.1 ∩ I p.2).card : ℝ) ≤ C * D p ^ (1 - n)) ∧
          (∀ t ∈ Set.Ioc ρ u,
            (((S.filter fun p => ρ ≤ D p).filter fun p => D p < t).card : ℝ) ≤
              M * t ^ (n - 1)) ∧
          (((S.filter fun p => ρ ≤ D p).card : ℝ) ≤ M * u ^ (n - 1)) ∧
          ((C : ℝ) * (M * ((n - 1) * Real.log (u / ρ) + 1)) ≤
            ((multipleThreshold d : ℝ) + (K : ℝ) *
              (Real.log (Fintype.card T) / Real.log 2) *
              ∑' k : ℕ, ((k : ℝ) ^ (d + 1))⁻¹) * ∑ i ∈ R, ((I i).card : ℝ))) :
    let p := ((d + 2 : ℕ) : ℝ) / (((d + 2 : ℕ) : ℝ) - 1)
    (∫ x, tubeMultiplicity f.tube x ^ p) ^ p⁻¹ ≤
      (2 ^ p * levelConstant d A K * (2 / (Real.log 2)^2)) ^ p⁻¹ *
        (Real.log (Fintype.card T)) ^ (2 * p⁻¹) := by
  classical
  apply f.logarithmic_squared_norm_bound_of_orderedOverlap hd hN K
  intro m hq hr
  letI := f.regularOrder m
  obtain ⟨D, ρ, u, C, M, hρ, hu, hsep, hfar, hcount, htotal, hbudget⟩ :=
    hlevels m hq hr
  have hn : (1 : ℝ) < ((d + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
  unfold regularOrderedOverlap
  refine globalOrderedOverlapBound_of_distance_split _ _ D _ ρ hn hρ _ C hsep ?_ ?_
  · intro p hp hlt hcut
    exact hfar p (Finset.mem_filter.mpr ⟨hp, hlt⟩) hcut
  · exact (mul_le_mul_of_nonneg_left
      (truncated_distance_integral_le _ D _ ρ u M hn hρ hu M.coe_nonneg hcount htotal)
      C.coe_nonneg).trans hbudget

end Kakeya.Ninety109
