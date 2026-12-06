module

public import Kakeya.Eighty9ExactPattern
public import Kakeya.Ninety139Endpoint

@[expose] public section

namespace Kakeya.Ninety109.TubeFamily

open Kakeya
open scoped NNReal

/-- Step 7 for concrete tubes. A tube through both points can serve as the
common parent in the angular packing estimate. -/
theorem two_point_overlap {T : Type*} [Fintype T] [DecidableEq T]
    {d : ℕ} {A : ℝ≥0} (f : TubeFamily T d A) (x y : Space (d + 2))
    (hD : 0 < dist x y) (hD3 : dist x y ≤ 3) :
    ((membershipPattern f.tube x ∩ membershipPattern f.tube y).card : ℝ) ≤
      (2 * 67 ^ (d + 1) + (32 * (A : ℝ)) ^ (d + 1)) / (dist x y) ^ (d + 1) := by
  classical
  let point : Bool → Space (d + 2) := fun j => if j then y else x
  let P (j : Bool) : Set (Space (d + 2)) := {point j}
  have hI (j : Bool) : incidence f.tube P j = membershipPattern f.tube (point j) := by
    ext t
    simp [incidence, P]
  by_cases h : (membershipPattern f.tube x ∩ membershipPattern f.tube y).Nonempty
  · obtain ⟨b, hb⟩ := h
    obtain ⟨hbx, hby⟩ := Finset.mem_inter.mp hb
    have h := f.two_piece_overlap_of_common_parent b P false true (dist x y) hD hD3
      (by
        intro u hu v hv
        have hu' : u = x := by simpa [P, point] using hu
        have hv' : v = y := by simpa [P, point] using hv
        subst u
        subst v
        exact le_rfl)
      (by
        intro t ht
        simp only [Finset.mem_inter, hI] at ht
        obtain ⟨htx, hty⟩ := ht
        exact ⟨x, by simp [P, point], y, by simp [P, point],
          (mem_membershipPattern _ _ _).mp hbx, (mem_membershipPattern _ _ _).mp htx,
          (mem_membershipPattern _ _ _).mp hby, (mem_membershipPattern _ _ _).mp hty⟩)
    have hexp : 1 - ((d + 2 : ℕ) : ℝ) = -((d + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have he : @Inter.inter (Finset T) (@Finset.instInter T (fun a b =>
        Classical.propDecidable (a = b))) (membershipPattern f.tube (point false))
        (membershipPattern f.tube (point true)) =
        membershipPattern f.tube x ∩ membershipPattern f.tube y := by
      ext t
      simp [point, Finset.mem_inter]
    rw [hexp, Real.rpow_neg hD.le, Real.rpow_natCast, ← div_eq_mul_inv, hI, hI, he] at h
    exact h
  · simp only [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
    positivity

/-- A pair of points in a common unit tube has distance at most
`1 + 2 * δ`. This handles the bounded-distance input to Step 7. -/
theorem dist_le_of_mem_tube {T : Type*} [Fintype T]
    {d : ℕ} {A : ℝ≥0} (f : TubeFamily T d A) (b : T) {x y : Space (d + 2)}
    (hx : x ∈ f.tube b) (hy : y ∈ f.tube b) :
    dist x y ≤ 1 + 2 * f.δ := by
  obtain ⟨s, w, hs, _, hw, rfl⟩ := hx
  obtain ⟨t, z, ht, _, hz, rfl⟩ := hy
  have hst : |s - t| ≤ 1 := by
    obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
    obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [dist_eq_norm, show f.center b + s • f.direction b + w -
      (f.center b + t • f.direction b + z) = (s - t) • f.direction b + (w - z) by
        rw [sub_smul]
        abel]
  have hnorm := norm_add_le ((s - t) • f.direction b) (w - z)
  rw [norm_smul, f.unit, mul_one, Real.norm_eq_abs] at hnorm
  linarith [norm_sub_le w z]

theorem two_point_overlap_all {T : Type*} [Fintype T] [DecidableEq T]
    {d : ℕ} {A : ℝ≥0} (f : TubeFamily T d A) (x y : Space (d + 2))
    (hD : 0 < dist x y) :
    ((membershipPattern f.tube x ∩ membershipPattern f.tube y).card : ℝ) ≤
      (2 * 67 ^ (d + 1) + (32 * (A : ℝ)) ^ (d + 1)) / (dist x y) ^ (d + 1) := by
  by_cases h : (membershipPattern f.tube x ∩ membershipPattern f.tube y).Nonempty
  · obtain ⟨b, hb⟩ := h
    obtain ⟨hbx, hby⟩ := Finset.mem_inter.mp hb
    have hdist := f.dist_le_of_mem_tube b
      ((mem_membershipPattern _ _ _).mp hbx) ((mem_membershipPattern _ _ _).mp hby)
    by_cases hD3 : dist x y ≤ 3
    · exact f.two_point_overlap x y hD hD3
    · have hsmall : dist x y ≤ 32 * f.δ := by linarith
      have hcard : ((membershipPattern f.tube x ∩ membershipPattern f.tube y).card : ℝ) ≤
          Fintype.card T := by exact_mod_cast Finset.card_le_univ _
      apply (le_div_iff₀ (pow_pos hD _)).2
      calc
        _ ≤ (Fintype.card T : ℝ) * (32 * f.δ) ^ (d + 1) :=
          mul_le_mul hcard (pow_le_pow_left₀ hD.le hsmall _) (by positivity) (by positivity)
        _ = 32 ^ (d + 1) * ((Fintype.card T : ℝ) * f.δ ^ (d + 1)) := by rw [mul_pow]; ring
        _ ≤ 32 ^ (d + 1) * (A : ℝ) ^ (d + 1) :=
          mul_le_mul_of_nonneg_left f.normalization (by positivity)
        _ ≤ _ := by rw [← mul_pow]; exact le_add_of_nonneg_left (by positivity)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
    positivity

end Kakeya.Ninety109.TubeFamily
