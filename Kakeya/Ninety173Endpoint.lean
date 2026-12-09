module

public import Kakeya.Ninety159Endpoint
public import Kakeya.Ninety173DistanceSplit
public import Kakeya.Ninety173ShortDistance

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace Kakeya.Ninety173

open Kakeya.Eighty4 Kakeya.Ninety21 Kakeya.Ninety109 Kakeya.Ninety152
open Kakeya.Ninety159 (CylinderCover axialLength axialLengthConstant axialLengthConstant_pos)

/-- The representative hypotheses for the three ranges in revision 173. -/
structure CylinderShells {d : ℕ} {T B : Type*}
    [Fintype T] [DecidableEq T] [LinearOrder B]
    {μ : Measure (Space (d + 1))} {tubes : T → Set (Space (d + 1))}
    {m V} (s : CylinderLevel (B := B) μ tubes m V) (δ ρ c : ℝ) : Prop where
  global_sep : ∀ i ∈ s.occupied, ∀ j ∈ s.occupied, i ≠ j →
    δ / 2 ≤ dist (s.point i) (s.point j)
  radial_sep : RadialShellSeparation s δ ρ c
  medium_sep : ∀ i ∈ s.occupied, ∀ h : ℕ,
    let r := (2 : ℝ) ^ h * (δ / 2)
    let J := Ninety153.shellNeighbors s.occupied (membershipPattern tubes ∘ s.point)
      s.point i (max r (max (δ / 2) (shortCutoff δ ρ))) (min (2 * r) ρ)
    ∀ j ∈ J, ∀ l ∈ J, j ≠ l → c * r ≤ dist (s.point j) (s.point l)
  long_sep : ∀ i ∈ s.occupied, ∀ h : ℕ,
    let r := (2 : ℝ) ^ h * ρ
    let J := Ninety153.shellNeighbors s.occupied (membershipPattern tubes ∘ s.point)
      s.point i r (2 * r)
    ∀ j ∈ J, ∀ l ∈ J, j ≠ l → c * r ≤ dist (s.point j) (s.point l)

noncomputable def shortOverlapCoefficient (d : ℕ) (c : ℝ≥0) : ℝ≥0 :=
  2 * (2 * ((d : ℝ≥0) + 1) * (1 + 2 / c) ^ d)

noncomputable def mediumOverlapCoefficient (d extra : ℕ) (c : ℝ≥0) : ℝ≥0 :=
  2 * (1 + 4 / c) ^ (d + 1) * ((extra : ℝ≥0) + 3)

noncomputable def radialShellOverlapConstant (d extra : ℕ) (σ c pairConstant : ℝ≥0) : ℝ≥0 :=
  Ninety153.shellOverlapConstant d σ c pairConstant
    (shortOverlapCoefficient d c + mediumOverlapCoefficient d extra c)

variable {T B : Type*} [Fintype T] [DecidableEq T] [LinearOrder B] {d : ℕ} {A : ℝ≥0}

/-- Combine Lemma 4.1 on the short shells with the medium and long estimates. -/
theorem overlap_of_radial_shells (f : TubeFamily T d A) {m V}
    (s : CylinderLevel (B := B) f.supportVolume f.tube m V)
    (hδ : f.δ ≤ 1) (hN : 2 ≤ Fintype.card T)
    (hLarge : ¬ (Fintype.card T : ℝ) ^ 2 * f.δ ^ (d + 1) ≤ 1)
    (c : ℝ≥0) (hc : 0 < c) (extra : ℕ)
    (hσ_le : (axialLengthConstant d A : ℝ) ≤ (2 : ℝ) ^ extra)
    (shells : CylinderShells s f.δ (axialLength (d := d) (A := A) m) c) :
    GlobalOrderedOverlapBound
      (radialShellOverlapConstant (d + 1) extra (axialLengthConstant d A) c
        (Ninety153.pairConstant d A) * (Nat.log 2 (Fintype.card T) + 1 : ℕ) : ℝ≥0)
      s.occupied (membershipPattern f.tube ∘ s.point) := by
  let σ := axialLengthConstant d A
  let q := dyadicScale (Fintype.card T) m
  let ρ := Ninety153.cylinderRadius σ q (d + 1)
  let b := shortCutoff f.δ ρ
  let L := Nat.log 2 (Fintype.card T) + 1
  let Hmedium := (extra + 1) + 2 * L
  have hσ : 0 < σ := axialLengthConstant_pos d A
  have hσR : 0 < (σ : ℝ) := by exact_mod_cast hσ
  have hq : 0 < q := dyadicScale_pos _ _
  have hqOne : 1 ≤ q := one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ))
  have hρ : 0 < ρ := Ninety153.cylinderRadius_pos _ hσR hq
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hmL : m.val ≤ L := Nat.le_of_lt m.isLt
  have hShortTop : b ≤ (2 : ℝ) ^ m.val * (f.δ / 2) := by
    have hσTwo : (2 : ℝ) ≤ σ := by
      change (2 : ℝ) ≤ ↑((2 : ℝ≥0) * (1 + Ninety153.pairConstant d A))
      push_cast
      linarith [(Ninety153.pairConstant d A).coe_nonneg]
    have hInverse : (2 : ℝ) / σ ≤ 1 := (div_le_one hσR).2 hσTwo
    let α : ℝ := 1 / ((d + 1 : ℕ) : ℝ)
    have hα : α ≤ 1 := by
      dsimp [α]
      have hd : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
      exact (div_le_one (by positivity)).2 hd
    have hPower : q ^ α ≤ q := Real.rpow_le_self_of_one_le hqOne hα
    calc
      b ≤ f.δ / ρ := min_le_right _ _
      _ = (f.δ / 2) * ((2 / (σ : ℝ)) * q ^ α) := by
        change f.δ / ((σ : ℝ) / q ^ α) = _
        field_simp [hσR.ne', (Real.rpow_pos_of_pos hq α).ne'] <;> ring
      _ ≤ (f.δ / 2) * (1 * q) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hInverse hPower (Real.rpow_nonneg hq.le _) (by positivity))
          (half_pos f.positive).le
      _ = (2 : ℝ) ^ m.val * (f.δ / 2) := by
        change _ * (1 * (2 : ℝ) ^ m.val) = (2 : ℝ) ^ m.val * _
        ring
  have hMediumTop : ρ ≤ (2 : ℝ) ^ Hmedium * (f.δ / 2) := by
    calc
      ρ ≤ (2 : ℝ) ^ (extra + 2 * L) * f.δ :=
        Ninety159.cylinderRadius_le_dyadic_mul_delta_of_large_count
          f.positive hδ σ.coe_nonneg hqOne hσ_le hN hLarge
      _ = (2 : ℝ) ^ Hmedium * (f.δ / 2) := by
        change _ = (2 : ℝ) ^ ((extra + 1) + 2 * L) * (f.δ / 2)
        rw [show (extra + 1) + 2 * L = (extra + 2 * L) + 1 by omega, pow_succ]
        ring
  have hMediumCount : Hmedium ≤ (extra + 3) * L := by
    have h := Ninety159.dyadic_scale_count_le (extra + 1) (Fintype.card T)
    change Hmedium ≤ ((extra + 1) + 2) * L at h
    rw [show (extra + 1) + 2 = extra + 3 by omega] at h
    exact h
  change GlobalOrderedOverlapBound (radialShellOverlapConstant (d + 1) extra σ c
    (Ninety153.pairConstant d A) * L : ℝ≥0) s.occupied (membershipPattern f.tube ∘ s.point)
  unfold radialShellOverlapConstant
  refine overlap_of_distance_split s (by omega) (f.δ / 2) (half_pos f.positive)
    σ c (Ninety153.pairConstant d A) (shortOverlapCoefficient (d + 1) c)
    (mediumOverlapCoefficient (d + 1) extra c) hσ hc b L hL hmL shells.global_sep
    ?_ ?_ shells.long_sep (fun _ _ _ _ hD => f.two_point_overlap_all _ _ hD)
  · have h := short_overlap_le_of_radial_separation s f.δ ρ (c : ℝ) f.positive hρ
      (by exact_mod_cast hc) m.val hShortTop shells.radial_sep
    refine h.trans ?_
    have hCount : (m.val : ℝ) ≤ (L : ℝ) := by exact_mod_cast hmL
    have hFactor : 0 ≤ 2 * (2 * ((d + 1 : ℕ) + 1 : ℝ) * (1 + 2 / (c : ℝ)) ^ (d + 1)) :=
      by positivity
    simpa [shortOverlapCoefficient, mul_assoc] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCount hFactor)
        (show 0 ≤ q * (s.occupied.card : ℝ) by positivity)
  · have h := Ninety159.middle_overlap_le s (f.δ / 2) b ρ (c : ℝ) (half_pos f.positive)
      (by exact_mod_cast hc) Hmedium hMediumTop (fun i hi h _ => shells.medium_sep i hi h)
    refine h.trans ?_
    have hCount : (Hmedium : ℝ) ≤ ((extra : ℝ) + 3) * (L : ℝ) := by exact_mod_cast hMediumCount
    have hFactor : 0 ≤ 2 * (1 + 4 / (c : ℝ)) ^ (d + 1 + 1) := by positivity
    simpa [mediumOverlapCoefficient, mul_assoc] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCount hFactor)
        (show 0 ≤ q * (s.occupied.card : ℝ) by positivity)

/-- The revision 173 endpoint for unit tubes, with Step 8 conditional on
separation of the radial images and Steps 9–10 on shell-scale separation. -/
theorem logarithmic_squared_norm_of_tube_family_of_radial_shells
    (f : TubeFamily T d A) (hδ : f.δ ≤ 1) (hN : 2 ≤ Fintype.card T)
    (c : ℝ≥0) (hc : 0 < c) (extra : ℕ)
    (hσ_le : (axialLengthConstant d A : ℝ) ≤ (2 : ℝ) ^ extra)
    (cover : ∀ m : DyadicIndex (Fintype.card T), 0 < m.val → CylinderCover f m B)
    (shells : (¬ (Fintype.card T : ℝ) ^ 2 * f.δ ^ (d + 1) ≤ 1) →
      ∀ m hm, CylinderShells ((cover m hm).toCylinderLevel f)
        f.δ (axialLength (d := d) (A := A) m) c) :
    let n : ℕ := d + 2
    let p : ℝ := (n : ℝ) / ((n : ℝ) - 1)
    let V := max (Ninety153.volumeConstant d A : ℝ) (3 * tripleRadiusTransverseCoefficient d)
    let K := radialShellOverlapConstant (d + 1) extra (axialLengthConstant d A) c
      (Ninety153.pairConstant d A)
    (∫ x, tubeMultiplicity f.tube x ^ p ∂volume) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ((2 : ℝ) ^ p * (V * (1 + 2 * (K : ℝ))) *
        (2 * Real.log (Fintype.card T : ℝ) / Real.log 2) ^ 2) ^ (((n : ℝ) - 1) / (n : ℝ)) :=
  Ninety159.logarithmic_squared_norm_of_tube_family_of_large_overlap f hδ hN _ cover
    fun hLarge m hm =>
      overlap_of_radial_shells f ((cover m hm).toCylinderLevel f) hδ hN hLarge c hc
        extra hσ_le (shells hLarge m hm)

end Kakeya.Ninety173
