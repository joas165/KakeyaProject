module

public import Kakeya.Ninety153Endpoint
public import Kakeya.Ninety182DirectionPacking
public import Kakeya.Ninety182Shells
public import Kakeya.Ninety182Vitali

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace Kakeya.Ninety182

open Kakeya.Conditional Kakeya.Eighty4 Kakeya.Ninety21 Kakeya.Ninety109

variable {T : Type*} [Fintype T] [DecidableEq T] {d : ℕ} {A : ℝ≥0}

/-- Step 8. Count the Vitali balls using the first and second incidence moments. -/
theorem VitaliLevel.count_mul_le {n : ℕ} {tubes : T → Set (Space n)}
    {m : DyadicIndex (Fintype.card T)} {δ : ℝ} (v : VitaliLevel tubes m δ)
    {ρ : ℝ} (M K : ℝ≥0) (hδ : 0 < δ) (hScale : δ ≤ (M : ℝ) * ρ)
    (hOverlap : GlobalOrderedOverlapBound (K * Real.toNNReal (ρ / δ) : ℝ≥0)
      Finset.univ v.incidence) :
    dyadicScale (Fintype.card T) m * (v.count : ℝ) ≤
      ((M : ℝ) + 2 * (K : ℝ)) * (ρ / δ) * Fintype.card T := by
  have hAbsorb : 1 ≤ (M : ℝ) * (ρ / δ) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hδ).2 (by simpa using hScale)
  have hRatio : 0 ≤ ρ / δ := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos M.coe_nonneg h.le]
  have hMass : (∑ i : Fin v.count, ((v.incidence i).card : ℝ)) ≤
      (1 + 2 * ((K : ℝ) * (ρ / δ))) * Fintype.card T := by
    simpa only [NNReal.coe_mul, Real.coe_toNNReal _ hRatio] using
      incidence_sum_of_global_ordered_overlap _ _ _ hOverlap
  calc
    _ = ∑ _i : Fin v.count, dyadicScale (Fintype.card T) m := by simp [mul_comm]
    _ ≤ ∑ i : Fin v.count, ((v.incidence i).card : ℝ) :=
      Finset.sum_le_sum fun i _ => (v.incidence_card i).1
    _ ≤ _ := hMass
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ (M : ℝ) * (ρ / δ) + 2 * ((K : ℝ) * (ρ / δ)) := add_le_add hAbsorb le_rfl
        _ = _ := by ring

private theorem level_count_le_log {N : ℕ} (hN : 2 ≤ N) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) / Real.log 2 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hPow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hLogPow := Real.log_le_log (pow_pos (by norm_num) _) hPow
  rw [Real.log_pow] at hLogPow
  have hLogN := Real.log_le_log (by norm_num) hN'
  apply (le_div_iff₀ (Real.log_pos (by norm_num))).2
  push_cast
  nlinarith

private theorem transverse_dimension (d : ℕ) :
    ((d + 2 : ℕ) : ℝ) - 1 = ((d + 1 : ℕ) : ℝ) := by push_cast; ring

/-- One level's contribution, obtained by combining the ball volume with the
count from Step 8. -/
theorem level_budget (f : TubeFamily T d A) [Nonempty T]
    {m : DyadicIndex (Fintype.card T)} (v : VitaliLevel f.tube m f.δ)
    (hd : 1 ≤ d) (c : ℝ≥0) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hShell : LinearShellSeparation Finset.univ v.incidence v.center f.δ c) :
    let n := d + 2
    let K := linearShellOverlapConstant d c (Ninety153.pairConstant d A)
    dyadicScale (Fintype.card T) m ^ (1 + 1 / ((n : ℝ) - 1)) *
        mass f.supportVolume (concreteDyadicBand f.tube m) ≤
      ballVolumeConstant n * ((A : ℝ) + 2 * (K : ℝ)) * (A : ℝ) ^ (d + 1) := by
  let q := dyadicScale (Fintype.card T) m
  let a := (1 : ℝ) / ((d + 1 : ℕ) : ℝ)
  let ρ := Ninety153.cylinderRadius 1 q (d + 1)
  let D := Ninety153.pairConstant d A
  let K := linearShellOverlapConstant d c D
  have hq : 0 < q := dyadicScale_pos _ _
  have hqN : q ≤ (Fintype.card T : ℝ) := dyadicScale_le_card m
  have hqPower : 0 < q ^ a := Real.rpow_pos_of_pos hq _
  have hρ : 0 < ρ := Ninety153.cylinderRadius_pos _ (by norm_num) hq
  have hρpow : ρ ^ (d + 1) = q⁻¹ := by
    change Ninety153.cylinderRadius 1 q (d + 1) ^ (d + 1) = _
    rw [Ninety153.cylinderRadius_pow (d + 1) 1 hq (by omega), one_pow, one_div]
  have hScale : f.δ ≤ (A : ℝ) * ρ := by
    suffices h : f.δ * q ^ a ≤ (A : ℝ) by
      change f.δ ≤ (A : ℝ) * (1 / q ^ a)
      rw [mul_one_div]
      exact (le_div_iff₀ hqPower).2 h
    have h := f.scale
    rw [transverse_dimension d] at h
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq.le hqN (by positivity))
      f.positive.le).trans h
  have hOverlap := overlap_of_linear_shells Finset.univ v.incidence v.center hd
    f.positive hq hρ hρpow c D hc hc₁
    (fun i _ j _ hij => (show f.δ ≤ 2 * f.δ by linarith [f.positive]).trans
      (v.separated i j hij)) hShell
    (fun i _ => (v.incidence_card i).2.le) (fun i _ => (v.incidence_card i).1)
    (fun i _ j _ hdist => f.two_point_overlap_all (v.center i) (v.center j) hdist)
  have hCount : q * (v.count : ℝ) ≤ ((A : ℝ) + 2 * (K : ℝ)) *
      (ρ / f.δ) * Fintype.card T :=
    v.count_mul_le A K f.positive hScale hOverlap
  have hMass := v.mass_bound f.supportVolume f.supportVolume_le f.positive f.measurable
  have hBall : 0 ≤ ballVolumeConstant (d + 2) := ballVolumeConstant_nonneg _
  have hCancel : q ^ a * ρ = 1 := by
    change q ^ a * (1 / q ^ a) = 1
    field_simp [hqPower.ne']
  have hδCancel : f.δ ^ (d + 2) / f.δ = f.δ ^ (d + 1) := by
    rw [pow_succ f.δ (d + 1), mul_div_cancel_right₀ _ f.positive.ne']
  dsimp only
  rw [transverse_dimension d]
  change q ^ (1 + a) * mass f.supportVolume (concreteDyadicBand f.tube m) ≤ _
  rw [Real.rpow_add hq, Real.rpow_one]
  calc
    _ ≤ (q * q ^ a) * ((v.count : ℝ) * (ballVolumeConstant (d + 2) * f.δ ^ (d + 2))) :=
      mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = (q ^ a * (ballVolumeConstant (d + 2) * f.δ ^ (d + 2))) * (q * v.count) := by ring
    _ ≤ (q ^ a * (ballVolumeConstant (d + 2) * f.δ ^ (d + 2))) *
        (((A : ℝ) + 2 * (K : ℝ)) * (ρ / f.δ) * Fintype.card T) :=
      mul_le_mul_of_nonneg_left hCount
        (mul_nonneg hqPower.le (mul_nonneg hBall (pow_nonneg f.positive.le _)))
    _ = (q ^ a * ρ) * (ballVolumeConstant (d + 2) * ((A : ℝ) + 2 * (K : ℝ))) *
        (Fintype.card T * (f.δ ^ (d + 2) / f.δ)) := by ring
    _ ≤ _ := by
      rw [hCancel, one_mul, hδCancel]
      exact mul_le_mul_of_nonneg_left f.normalization (by positivity)

/-- A uniform budget for both the unit level and the higher multiplicity levels. -/
noncomputable def levelConstant (d : ℕ) (A c : ℝ≥0) : ℝ :=
  max (3 * tripleRadiusTransverseCoefficient d * (A : ℝ) ^ (d + 1))
    (ballVolumeConstant (d + 2) *
      ((A : ℝ) + 2 * (linearShellOverlapConstant d c (Ninety153.pairConstant d A) : ℝ)) *
      (A : ℝ) ^ (d + 1))

/-- Revision 182's logarithmic endpoint, conditional on the existence, at each
level above the unit level, of a Vitali cover satisfying Step 7's shell-scale
separation for its contributing pairs. -/
theorem logarithmic_norm_of_tube_family_of_linear_shells
    (f : TubeFamily T d A) (hd : 1 ≤ d) (hδ : f.δ ≤ 1) (hN : 2 ≤ Fintype.card T)
    (c : ℝ≥0) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hShells : ∀ m : DyadicIndex (Fintype.card T), 0 < m.val →
      ∃ v : VitaliLevel f.tube m f.δ,
        LinearShellSeparation Finset.univ v.incidence v.center f.δ c) :
    let n := d + 2
    let p : ℝ := (n : ℝ) / ((n : ℝ) - 1)
    (∫ x, tubeMultiplicity f.tube x ^ p ∂volume) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ((2 : ℝ) ^ p * levelConstant d A c *
        (2 * Real.log (Fintype.card T : ℝ) / Real.log 2)) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
  let : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  let n := d + 2
  let p : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by dsimp [n]; omega)
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  have hLevel (m : DyadicIndex (Fintype.card T)) :
      dyadicScale (Fintype.card T) m ^ (1 + (1 : ℝ) / ((n : ℝ) - 1)) *
        mass f.supportVolume (concreteDyadicBand f.tube m) ≤ levelConstant d A c := by
    rcases Nat.eq_zero_or_pos m.val with hm | hm
    · exact (Ninety152.unit_level_budget f.supportVolume f.tube f.measurable m hm _).trans
        ((Ninety153.tube_family_mass_sum_le f f.supportVolume f.supportVolume_le hδ).trans
          (le_max_left _ _))
    · obtain ⟨v, hSep⟩ := hShells m hm
      exact (level_budget f v hd c hc hc₁ hSep).trans (le_max_right _ _)
  have hNorm := Kakeya.Eighty9.logarithmic_norm_from_level_budgets f.supportVolume
    f.tube n (by dsimp [n]; omega) (levelConstant d A c) f.measurable hLevel
  change (∫ x, tubeMultiplicity f.tube x ^ p ∂f.supportVolume) ^
      (((n : ℝ) - 1) / (n : ℝ)) ≤ _ at hNorm
  rw [Ninety153.integral_on_support_eq f p hp] at hNorm
  have hTube : 0 ≤ tripleRadiusTransverseCoefficient d := ENNReal.toReal_nonneg
  have hκ : 0 ≤ levelConstant d A c := le_trans (by positivity) (le_max_left _ _)
  exact hNorm.trans (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left (level_count_le_log hN) (by positivity))
    (div_nonneg (by linarith) (by linarith)))

/-- The conditional endpoint with the direction-packing scale fixed by the
dimension. The tubes are specified by their centers, unit directions, and radius. -/
theorem logarithmic_norm_of_separated_directions_of_linear_shells
    (center direction : T → Space (d + 2)) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hUnit : ∀ i, ‖direction i‖ = 1)
    (hSep : ∀ i j, i ≠ j → δ ≤ dist (direction i) (direction j))
    (hd : 1 ≤ d) (hN : 2 ≤ Fintype.card T) (c : ℝ≥0) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hShells : ∀ m : DyadicIndex (Fintype.card T), 0 < m.val →
      ∃ v : VitaliLevel (fun i => unitTube (center i) (direction i) δ) m δ,
        LinearShellSeparation Finset.univ v.incidence v.center δ c) :
    let tubes := fun i => unitTube (center i) (direction i) δ
    let n := d + 2
    let p : ℝ := (n : ℝ) / ((n : ℝ) - 1)
    (∫ x, tubeMultiplicity tubes x ^ p ∂volume) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ((2 : ℝ) ^ p * levelConstant d (directionPackingScale d) c *
        (2 * Real.log (Fintype.card T : ℝ) / Real.log 2)) ^ (((n : ℝ) - 1) / (n : ℝ)) :=
  logarithmic_norm_of_tube_family_of_linear_shells
    (tubeFamilyOfSeparatedDirections center direction hδ hδ₁ hUnit hSep)
    hd hδ₁ hN c hc hc₁ hShells

end Kakeya.Ninety182
