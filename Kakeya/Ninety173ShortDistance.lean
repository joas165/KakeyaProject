module

public import Kakeya.Ninety159Middle
public import Kakeya.Ninety159ShellPacking

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace Kakeya.Ninety173

open Kakeya.Eighty4 Kakeya.Ninety152

noncomputable def shortCutoff (δ ρ : ℝ) : ℝ :=
  min ρ (δ / ρ)

/-- Push a point along its ray from the root to the prescribed radius. -/
noncomputable def radialImage {n : ℕ} (root point : Space n) (r : ℝ) : Space n :=
  root + (r / dist root point) • (point - root)

theorem dist_radialImage {n : ℕ} (root point : Space n) {r : ℝ}
    (hD : 0 < dist root point) (hr : 0 ≤ r) :
    dist (radialImage root point r) root = r := by
  rw [radialImage, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hr dist_nonneg), ← dist_eq_norm, dist_comm point root]
  exact div_mul_cancel₀ _ hD.ne'

variable {d : ℕ} {T B : Type*} [Fintype T] [DecidableEq T] [LinearOrder B]
variable {μ : Measure (Space (d + 1))} {tubes : T → Set (Space (d + 1))}
variable {m : DyadicIndex (Fintype.card T)} {V : ℝ}

/-- The conditional input for the uniform case of Lemma 4.1.
For each short shell, the radial images must be separated at scale `c * ρ / 2`. -/
def RadialShellSeparation (s : CylinderLevel (B := B) μ tubes m V) (δ ρ c : ℝ) : Prop :=
  ∀ i ∈ s.occupied, ∀ h : ℕ,
    let r := (2 : ℝ) ^ h * (δ / 2)
    let J := Ninety153.shellNeighbors s.occupied (membershipPattern tubes ∘ s.point)
      s.point i r (min (2 * r) (shortCutoff δ ρ))
    let image := fun j => radialImage (s.point i) (s.point j) (min (2 * r) (ρ / 2))
    ∀ j ∈ J, ∀ l ∈ J, j ≠ l → c * ρ / 2 ≤ dist (image j) (image l)

/-- Lemma 4.1 bounds the shell population, and the dyadic multiplicity band
then bounds its overlap. The original tube incidences supply the weights. -/
theorem short_overlap_le_of_radial_separation
    (s : CylinderLevel (B := B) μ tubes m V)
    (δ ρ c : ℝ) (hδ : 0 < δ) (hρ : 0 < ρ) (hc : 0 < c) (H : ℕ)
    (hTop : shortCutoff δ ρ ≤ (2 : ℝ) ^ H * (δ / 2))
    (hSep : RadialShellSeparation s δ ρ c) :
    (∑ i ∈ s.occupied, ∑ j ∈ Ninety159.middleNeighbors s.occupied s.point i
        (δ / 2) (δ / 2) (shortCutoff δ ρ),
      ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ)) ≤
      (2 * (2 * (d + 1 : ℝ) * (1 + 2 / c) ^ d)) * (H : ℝ) *
        (dyadicScale (Fintype.card T) m * s.occupied.card) := by
  classical
  apply Ninety159.middle_overlap_le_of_shell_card s (δ / 2) (δ / 2) (shortCutoff δ ρ)
    _ (by positivity) H hTop
  intro i hi h _
  let r := (2 : ℝ) ^ h * (δ / 2)
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hbase : δ / 2 ≤ r := by
    change δ / 2 ≤ (2 : ℝ) ^ h * (δ / 2)
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  change ((Ninety153.shellNeighbors s.occupied (membershipPattern tubes ∘ s.point)
    s.point i (max r (max (δ / 2) (δ / 2))) (min (2 * r) (shortCutoff δ ρ))).card : ℝ) ≤ _
  rw [max_self, max_eq_left hbase]
  let J := Ninety153.shellNeighbors s.occupied (membershipPattern tubes ∘ s.point)
    s.point i r (min (2 * r) (shortCutoff δ ρ))
  let radius := min (2 * r) (ρ / 2)
  exact Ninety159.euclidean_sphere_card_le_of_scale J
    (fun j => radialImage (s.point i) (s.point j) radius) (s.point i) hc hρ
    (le_min (by positivity) (by positivity)) (min_le_right _ _)
    (fun j hj => dist_radialImage _ _ (hr.trans_le (Finset.mem_filter.mp hj).2.2.2.1)
      (le_min (by positivity) (by positivity))) (hSep i hi h)

end Kakeya.Ninety173
