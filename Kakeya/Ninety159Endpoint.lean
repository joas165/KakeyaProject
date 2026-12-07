module

public import Kakeya.Ninety159Cylinders
public import Kakeya.Ninety159Middle
public import Kakeya.Ninety159Scale
public import Kakeya.Ninety159SmallThickness

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace Kakeya.Ninety159

open Kakeya.Conditional Kakeya.Eighty4 Kakeya.Ninety21 Kakeya.Ninety109 Kakeya.Ninety152

variable {T B : Type*} [Fintype T] [DecidableEq T] [LinearOrder B] {d : ℕ} {A : ℝ≥0}

private theorem dyadic_level_count_le_log {N : ℕ} (hN : 2 ≤ N) :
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

private theorem logarithmic_squared_norm_of_tube_family_of_overlap
    (f : TubeFamily T d A) (hδ : f.δ ≤ 1) (hN : 2 ≤ Fintype.card T) (K : ℝ≥0)
    (cover : ∀ m : DyadicIndex (Fintype.card T), 0 < m.val → CylinderCover f m B)
    (overlap : ∀ m hm, GlobalOrderedOverlapBound
      (K * (Nat.log 2 (Fintype.card T) + 1 : ℕ) : ℝ≥0) (cover m hm).occupied
      (membershipPattern f.tube ∘ (cover m hm).point)) :
    let n : ℕ := d + 2
    let p : ℝ := (n : ℝ) / ((n : ℝ) - 1)
    (∫ x, tubeMultiplicity f.tube x ^ p ∂volume) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ((2 : ℝ) ^ p * ((Ninety153.volumeConstant d A : ℝ) *
        (1 + 2 * (K : ℝ))) *
        (2 * Real.log (Fintype.card T : ℝ) / Real.log 2) ^ 2) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
  let σ := axialLengthConstant d A
  have hσ : 0 < σ := axialLengthConstant_pos d A
  have hσR : 0 < (σ : ℝ) := by exact_mod_cast hσ
  have hδpos := f.positive
  have hcoef : 0 ≤ tripleRadiusTransverseCoefficient d := ENNReal.toReal_nonneg
  have h := logarithmic_squared_norm_of_cylinders f.supportVolume f.tube (d + 2) (by omega)
    (Ninety153.volumeConstant d A) K (cylinderVolume f) f.measurable
    (by
      apply (Ninety153.tube_family_mass_sum_le f f.supportVolume f.supportVolume_le hδ).trans
      change _ ≤ (3 + 2 * (Ninety153.radiusConstant d A : ℝ)) *
        tripleRadiusTransverseCoefficient d * (A : ℝ) ^ (d + 1)
      gcongr
      exact le_add_of_nonneg_right (by positivity))
    (fun m hm => (cover m hm).toCylinderLevel f)
    (fun m => by
      have hr : 0 < axialLength (d := d) (A := A) m :=
        Ninety153.cylinderRadius_pos (d + 1) hσR (dyadicScale_pos _ m)
      unfold cylinderVolume
      positivity)
    (by
      intro m _
      apply (Ninety153.normalized_cylinder_volume d (dyadicScale_pos _ m) _ f.δ (σ : ℝ)
        (tripleRadiusTransverseCoefficient d) _ (mul_nonneg hcoef hσR.le) f.normalization).trans
      change (tripleRadiusTransverseCoefficient d) * (σ : ℝ) * (A : ℝ) ^ (d + 1) ≤ _
      have hσeq : (σ : ℝ) = 2 * (Ninety153.radiusConstant d A : ℝ) := by
        simp [σ, axialLengthConstant]
      rw [hσeq]
      change _ ≤ (3 + 2 * (Ninety153.radiusConstant d A : ℝ)) *
        tripleRadiusTransverseCoefficient d * (A : ℝ) ^ (d + 1)
      nlinarith [mul_nonneg hcoef (show 0 ≤ (A : ℝ) ^ (d + 1) by positivity)])
    overlap
  dsimp only at h ⊢
  have hn : (2 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d + 2 by omega)
  have hp : 0 < ((d + 2 : ℕ) : ℝ) / (((d + 2 : ℕ) : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  rw [Ninety153.integral_on_support_eq f _ hp] at h
  refine h.trans (Real.rpow_le_rpow (by positivity) ?_ (div_nonneg (by linarith) (by linarith)))
  gcongr
  exact dyadic_level_count_le_log hN

/-- The cylinder endpoint with a supplied overlap budget on the middle interval. -/
theorem logarithmic_squared_norm_of_tube_family (f : TubeFamily T d A) (hδ : f.δ ≤ 1)
    (hN : 2 ≤ Fintype.card T) (C : ℝ) (c residualConstant : ℝ≥0)
    (hc : 0 < c) (extra : ℕ) (hC : 1 ≤ C)
    (hC_le : C ≤ (2 : ℝ) ^ extra)
    (cover : ∀ m : DyadicIndex (Fintype.card T), 0 < m.val → CylinderCover f m B)
    (shells : ∀ m hm, SeparatedCylinderShells ((cover m hm).toCylinderLevel f)
      f.δ (axialLengthConstant d A) C c residualConstant) :
    let n : ℕ := d + 2
    let p : ℝ := (n : ℝ) / ((n : ℝ) - 1)
    (∫ x, tubeMultiplicity f.tube x ^ p ∂volume) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ((2 : ℝ) ^ p * ((Ninety153.volumeConstant d A : ℝ) *
        (1 + 2 * (shellOverlapConstant (d + 1) extra (axialLengthConstant d A) c
          (Ninety153.pairConstant d A) residualConstant : ℝ≥0))) *
        (2 * Real.log (Fintype.card T : ℝ) / Real.log 2) ^ 2) ^ (((n : ℝ) - 1) / (n : ℝ)) :=
  logarithmic_squared_norm_of_tube_family_of_overlap f hδ hN _ cover fun m hm =>
    overlap_of_manuscript_shells_uniform ((cover m hm).toCylinderLevel f) (by omega)
      f.δ f.positive (axialLengthConstant d A) C c (Ninety153.pairConstant d A) residualConstant
      (axialLengthConstant_pos d A) hc extra hC hC_le (shells m hm)
      (fun i _ j _ hD => f.two_point_overlap_all _ _ hD)

/-- Include the middle shell count in the uniform overlap coefficient. -/
noncomputable def fullShellOverlapConstant (d extra : ℕ) (σ c pairConstant : ℝ≥0) : ℝ≥0 :=
  shellOverlapConstant d extra σ c pairConstant (2 * (1 + 4 / c) ^ (d + 1) * (extra + 2))

/-- In the range where the total tube mass does not already give the endpoint,
the middle shells fit within a logarithmic number of dyadic scales. -/
theorem overlap_of_full_shells (f : TubeFamily T d A) {m V}
    (s : CylinderLevel (B := B) f.supportVolume f.tube m V)
    (hδ : f.δ ≤ 1) (hN : 2 ≤ Fintype.card T)
    (hLarge : ¬ (Fintype.card T : ℝ) ^ 2 * f.δ ^ (d + 1) ≤ 1)
    (C : ℝ) (c : ℝ≥0) (hc : 0 < c) (extra : ℕ) (hC : 1 ≤ C) (hC_le : C ≤ (2 : ℝ) ^ extra)
    (hσ_le : (axialLengthConstant d A : ℝ) ≤ (2 : ℝ) ^ extra)
    (shells : CylinderShellSeparation s f.δ (axialLengthConstant d A) c) :
    GlobalOrderedOverlapBound
      (fullShellOverlapConstant (d + 1) extra (axialLengthConstant d A) c
        (Ninety153.pairConstant d A) * (Nat.log 2 (Fintype.card T) + 1 : ℕ) : ℝ≥0)
      s.occupied (membershipPattern f.tube ∘ s.point) := by
  classical
  let σ := axialLengthConstant d A
  let q := dyadicScale (Fintype.card T) m
  let ρ := Ninety153.cylinderRadius σ q (d + 1)
  let b := shortCutoff f.δ σ q (d + 1) C
  let L := Nat.log 2 (Fintype.card T) + 1
  let H := extra + 2 * L
  let M : ℝ≥0 := 2 * (1 + 4 / c) ^ (d + 1 + 1)
  have hq : 1 ≤ q := one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ))
  have hTop : ρ ≤ (2 : ℝ) ^ H * f.δ :=
    cylinderRadius_le_dyadic_mul_delta_of_large_count f.positive hδ σ.coe_nonneg hq hσ_le hN hLarge
  have hH : (H : ℝ) ≤ ((extra : ℝ) + 2) * (L : ℝ) := by
    exact_mod_cast dyadic_scale_count_le extra (Fintype.card T)
  have hb : b ≤ f.δ * ((2 : ℝ) ^ extra * q) :=
    shortCutoff_le_dyadic (by omega) f.positive hq hC hC_le
  have hbρ : b ≤ ρ := min_le_left _ _
  let J (i : B) (lo hi : ℝ) :=
    Ninety153.shellNeighbors s.occupied (membershipPattern f.tube ∘ s.point) s.point i lo hi
  have hSubset (i : B) {lo lo' hi hi' : ℝ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
      J i lo hi ⊆ J i lo' hi' := by
    intro j hj
    obtain ⟨hjR, hij, hI, hl, hh⟩ := Finset.mem_filter.mp (show j ∈ J i lo hi from hj)
    exact Finset.mem_filter.mpr ⟨hjR, hij, hI, hlo.trans hl, hh.trans_le hhi⟩
  change GlobalOrderedOverlapBound
    (shellOverlapConstant (d + 1) extra σ c (Ninety153.pairConstant d A) (M * (extra + 2)) * L)
    s.occupied (membershipPattern f.tube ∘ s.point)
  apply Ninety153.overlap_of_shells_at_cutoff s (by omega) f.δ f.positive σ c
    (Ninety153.pairConstant d A) (M * (extra + 2)) (axialLengthConstant_pos d A) hc b extra L
    (by omega) (Nat.le_of_lt m.isLt) hb _ shells.long_sep _
    (fun i _ j _ hD => f.two_point_overlap_all (s.point i) (s.point j) hD)
  · intro i hi h
    dsimp only
    intro j hj l hl hjl
    have hSub := hSubset i (le_refl ((2 : ℝ) ^ h * f.δ))
      (min_le_min (le_refl (2 * ((2 : ℝ) ^ h * f.δ))) hbρ)
    exact shells.short_sep i hi h j (hSub hj) l (hSub hl) hjl
  · change (∑ i ∈ s.occupied, ∑ j ∈ Ninety153.residualNeighbors s.occupied s.point i f.δ b ρ,
      ((membershipPattern f.tube (s.point i) ∩ membershipPattern f.tube (s.point j)).card : ℝ)) ≤ _
    have hMiddle := middle_overlap_le s f.δ b ρ (c : ℝ) f.positive (by exact_mod_cast hc) H hTop
      (by
        intro i hi h _
        dsimp only
        intro j hj l hl hjl
        have hSub := hSubset i (le_max_left ((2 : ℝ) ^ h * f.δ) (max f.δ b))
          (le_refl (min (2 * ((2 : ℝ) ^ h * f.δ)) ρ))
        exact shells.short_sep i hi h j (hSub hj) l (hSub hl) hjl)
    calc
      _ = ∑ i ∈ s.occupied, ∑ j ∈ middleNeighbors s.occupied s.point i f.δ b ρ,
          ((membershipPattern f.tube (s.point i) ∩ membershipPattern f.tube (s.point j)).card : ℝ) :=
        Finset.sum_congr rfl fun i hi => by
          rw [residualNeighbors_eq_middleNeighbors hi shells.global_sep]
      _ ≤ (M : ℝ) * H * (q * s.occupied.card) := hMiddle
      _ ≤ _ := by
        push_cast
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH M.coe_nonneg)
            (mul_nonneg (by linarith : 0 ≤ q) (Nat.cast_nonneg s.occupied.card))

/-- A logarithmic overlap budget is needed only above the thickness threshold.
Below that threshold, total tube mass gives the bound directly. -/
theorem logarithmic_squared_norm_of_tube_family_of_large_overlap
    (f : TubeFamily T d A) (hδ : f.δ ≤ 1) (hN : 2 ≤ Fintype.card T)
    (K : ℝ≥0)
    (cover : ∀ m : DyadicIndex (Fintype.card T), 0 < m.val → CylinderCover f m B)
    (overlap : (¬ (Fintype.card T : ℝ) ^ 2 * f.δ ^ (d + 1) ≤ 1) →
      ∀ m hm, GlobalOrderedOverlapBound
        (K * (Nat.log 2 (Fintype.card T) + 1 : ℕ) : ℝ≥0) (cover m hm).occupied
        (membershipPattern f.tube ∘ (cover m hm).point)) :
    let n : ℕ := d + 2
    let p : ℝ := (n : ℝ) / ((n : ℝ) - 1)
    let V := max (Ninety153.volumeConstant d A : ℝ) (3 * tripleRadiusTransverseCoefficient d)
    (∫ x, tubeMultiplicity f.tube x ^ p ∂volume) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ((2 : ℝ) ^ p * (V * (1 + 2 * (K : ℝ))) *
        (2 * Real.log (Fintype.card T : ℝ) / Real.log 2) ^ 2) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
  let n := d + 2
  let p : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  let α : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  let W : ℝ := 3 * tripleRadiusTransverseCoefficient d
  let V := max (Ninety153.volumeConstant d A : ℝ) W
  let L := 2 * Real.log (Fintype.card T : ℝ) / Real.log 2
  change (∫ x, tubeMultiplicity f.tube x ^ p ∂volume) ^ α ≤
    ((2 : ℝ) ^ p * (V * (1 + 2 * (K : ℝ))) * L ^ 2) ^ α
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hα : 0 ≤ α := div_nonneg (by linarith) (by linarith)
  have hp : 0 ≤ p := div_nonneg (by linarith) (by linarith)
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hW : 0 ≤ W := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have hV : 0 ≤ V := hW.trans (le_max_right _ _)
  by_cases hSmall : (Fintype.card T : ℝ) ^ 2 * f.δ ^ (d + 1) ≤ 1
  · have hMoment : (∫ x, tubeMultiplicity f.tube x ^ p ∂volume) ≤ W :=
      tube_family_moment_le_of_small_thickness f hδ hSmall
    have hL : 1 ≤ L := le_trans
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (Nat.log 2 (Fintype.card T))))
      (dyadic_level_count_le_log hN)
    have hBound : W ≤ (2 : ℝ) ^ p * (V * (1 + 2 * (K : ℝ))) * L ^ 2 := calc
      W ≤ V := le_max_right _ _
      _ ≤ (2 : ℝ) ^ p * (V * (1 + 2 * (K : ℝ))) * L ^ 2 := by
        calc
          V ≤ V * (1 + 2 * (K : ℝ)) := le_mul_of_one_le_right hV (by linarith)
          _ ≤ (2 : ℝ) ^ p * (V * (1 + 2 * (K : ℝ))) :=
            le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) hp)
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
    exact Real.rpow_le_rpow
      (integral_nonneg fun x => Real.rpow_nonneg (tubeMultiplicity_nonneg _ x) _)
      (hMoment.trans hBound) hα
  · have h := logarithmic_squared_norm_of_tube_family_of_overlap f hδ hN K cover (overlap hSmall)
    refine h.trans (Real.rpow_le_rpow (by positivity) ?_ hα)
    gcongr
    exact le_max_left _ _

/-- The cylinder endpoint from representative separation on the short, middle,
and long shells. The thin-tube case uses the total tube mass. -/
theorem logarithmic_squared_norm_of_tube_family_of_full_shells
    (f : TubeFamily T d A) (hδ : f.δ ≤ 1) (hN : 2 ≤ Fintype.card T)
    (C : ℝ) (c : ℝ≥0) (hc : 0 < c) (extra : ℕ) (hC : 1 ≤ C) (hC_le : C ≤ (2 : ℝ) ^ extra)
    (hσ_le : (axialLengthConstant d A : ℝ) ≤ (2 : ℝ) ^ extra)
    (cover : ∀ m : DyadicIndex (Fintype.card T), 0 < m.val → CylinderCover f m B)
    (shells : (¬ (Fintype.card T : ℝ) ^ 2 * f.δ ^ (d + 1) ≤ 1) →
      ∀ m hm, CylinderShellSeparation ((cover m hm).toCylinderLevel f)
        f.δ (axialLengthConstant d A) c) :
    let n : ℕ := d + 2
    let p : ℝ := (n : ℝ) / ((n : ℝ) - 1)
    let V := max (Ninety153.volumeConstant d A : ℝ) (3 * tripleRadiusTransverseCoefficient d)
    let K := fullShellOverlapConstant (d + 1) extra (axialLengthConstant d A) c
      (Ninety153.pairConstant d A)
    (∫ x, tubeMultiplicity f.tube x ^ p ∂volume) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ((2 : ℝ) ^ p * (V * (1 + 2 * (K : ℝ))) *
        (2 * Real.log (Fintype.card T : ℝ) / Real.log 2) ^ 2) ^ (((n : ℝ) - 1) / (n : ℝ)) :=
  logarithmic_squared_norm_of_tube_family_of_large_overlap f hδ hN _ cover
    fun hLarge m hm =>
      overlap_of_full_shells f ((cover m hm).toCylinderLevel f) hδ hN hLarge C c hc
        extra hC hC_le hσ_le (shells hLarge m hm)

end Kakeya.Ninety159
