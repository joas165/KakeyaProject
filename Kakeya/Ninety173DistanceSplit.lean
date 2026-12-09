module

public import Kakeya.Ninety159Shells

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace Kakeya.Ninety173

open Kakeya.Eighty4 Kakeya.Ninety109 Kakeya.Ninety152
open Kakeya.Ninety153 (cylinderRadius shellNeighbors)
open Kakeya.Ninety159 (middleNeighbors)

private theorem below_radius_overlap_le {X T B : Type*}
    [MetricSpace X] [DecidableEq T] [LinearOrder B]
    (R : Finset B) (I : B → Finset T) (x : B → X) (i : B) (δ₀ b ρ : ℝ) :
    (∑ j ∈ middleNeighbors R x i δ₀ δ₀ ρ, ((I i ∩ I j).card : ℝ)) ≤
      (∑ j ∈ middleNeighbors R x i δ₀ δ₀ b, ((I i ∩ I j).card : ℝ)) +
      (∑ j ∈ middleNeighbors R x i δ₀ b ρ, ((I i ∩ I j).card : ℝ)) := by
  classical
  let w (j : B) := ((I i ∩ I j).card : ℝ)
  let below := middleNeighbors R x i δ₀ δ₀ ρ
  let short := middleNeighbors R x i δ₀ δ₀ b
  let middle := middleNeighbors R x i δ₀ b ρ
  have hCover : below ⊆ short ∪ middle := by
    intro j hj
    obtain ⟨hjR, hij, hlo, hhi⟩ := Finset.mem_filter.mp hj
    have hBaseline := (le_max_left δ₀ δ₀).trans hlo
    by_cases hShort : dist (x i) (x j) < b
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨hjR, hij, hlo, hShort⟩))
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨hjR, hij, max_le hBaseline (le_of_not_gt hShort), hhi⟩))
  have hDisjoint : Disjoint short middle := by
    refine Finset.disjoint_left.mpr ?_
    intro j hShort hMiddle
    have hlt := (Finset.mem_filter.mp hShort).2.2.2
    have hge := (Finset.mem_filter.mp hMiddle).2.2.1
    exact (not_lt_of_ge ((le_max_right δ₀ b).trans hge)) hlt
  change (∑ j ∈ below, w j) ≤ (∑ j ∈ short, w j) + ∑ j ∈ middle, w j
  calc
    _ ≤ ∑ j ∈ short ∪ middle, w j :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover (fun _ _ _ => by dsimp [w]; positivity)
    _ = _ := Finset.sum_union hDisjoint

/-- Combine the supplied short and medium overlap bounds with the geometric sum
over the separated long shells. Global separation sets the first distance. -/
theorem overlap_of_distance_split
    {d : ℕ} {T B : Type*} [Fintype T] [DecidableEq T] [LinearOrder B]
    {μ : Measure (Kakeya.Space (d + 1))} {tubes : T → Set (Kakeya.Space (d + 1))}
    {m V} (s : CylinderLevel (B := B) μ tubes m V)
    (hd : 1 ≤ d) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (σ c D₀ Cshort Cmiddle : ℝ≥0) (hσ : 0 < σ) (hc : 0 < c)
    (b : ℝ) (L : ℕ) (hL : 1 ≤ L) (hmL : m.val ≤ L)
    (hGlobal : ∀ i ∈ s.occupied, ∀ j ∈ s.occupied, i ≠ j →
      δ₀ ≤ dist (s.point i) (s.point j))
    (hShort :
      let q := dyadicScale (Fintype.card T) m
      (∑ i ∈ s.occupied, ∑ j ∈ middleNeighbors s.occupied s.point i δ₀ δ₀ b,
        ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ)) ≤
        (Cshort : ℝ) * (L : ℝ) * (q * s.occupied.card))
    (hMiddle :
      let q := dyadicScale (Fintype.card T) m
      let ρ := cylinderRadius σ q d
      (∑ i ∈ s.occupied, ∑ j ∈ middleNeighbors s.occupied s.point i δ₀ b ρ,
        ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ)) ≤
        (Cmiddle : ℝ) * (L : ℝ) * (q * s.occupied.card))
    (hLong :
      let ρ := cylinderRadius σ (dyadicScale (Fintype.card T) m) d
      ∀ i ∈ s.occupied, ∀ h : ℕ,
        let r := (2 : ℝ) ^ h * ρ
        let J := shellNeighbors s.occupied (membershipPattern tubes ∘ s.point) s.point i r (2 * r)
        ∀ j ∈ J, ∀ l ∈ J, j ≠ l → c * r ≤ dist (s.point j) (s.point l))
    (hPair : ∀ i ∈ s.occupied, ∀ j ∈ s.occupied, 0 < dist (s.point i) (s.point j) →
      ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ) ≤
        (D₀ : ℝ) / dist (s.point i) (s.point j) ^ d) :
    GlobalOrderedOverlapBound
      (Ninety153.shellOverlapConstant d σ c D₀ (Cshort + Cmiddle) * L : ℝ≥0)
      s.occupied (membershipPattern tubes ∘ s.point) := by
  classical
  let q := dyadicScale (Fintype.card T) m
  let ρ := cylinderRadius σ q d
  have hOnePow (h : ℕ) : 1 ≤ (2 : ℝ) ^ h := one_le_pow₀ (by norm_num)
  have hBase (h : ℕ) : δ₀ ≤ (2 : ℝ) ^ h * δ₀ := le_mul_of_one_le_left hδ₀.le (hOnePow h)
  have hb : δ₀ ≤ δ₀ * ((2 : ℝ) ^ (0 : ℕ) * q) := by
    simpa [q, dyadicScale, mul_comm] using hBase m.val
  have h := Ninety153.overlap_of_shells_at_cutoff s hd δ₀ hδ₀ σ c D₀ (Cshort + Cmiddle)
    hσ hc δ₀ 0 L hL hmL hb ?_ hLong ?_ hPair
  · simpa only [Ninety153.shellOverlapConstantAtCutoff, Ninety153.shellOverlapConstant,
      Nat.cast_zero, mul_zero, add_zero] using h
  · intro i _ h
    dsimp only
    intro j hj
    obtain ⟨_, _, _, hlo, hhi⟩ := Finset.mem_filter.mp hj
    exact False.elim ((not_lt_of_ge ((hBase h).trans hlo)) (hhi.trans_le (min_le_right _ _)))
  · let I := membershipPattern tubes ∘ s.point
    let w (i j : B) := ((I i ∩ I j).card : ℝ)
    let R := s.occupied
    change (∑ i ∈ R, ∑ j ∈ Ninety153.residualNeighbors R s.point i δ₀ δ₀ ρ, w i j) ≤ _
    calc
      _ = ∑ i ∈ R, ∑ j ∈ middleNeighbors R s.point i δ₀ δ₀ ρ, w i j := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Ninety159.residualNeighbors_eq_middleNeighbors hi hGlobal]
      _ ≤ ∑ i ∈ R, ((∑ j ∈ middleNeighbors R s.point i δ₀ δ₀ b, w i j) +
          ∑ j ∈ middleNeighbors R s.point i δ₀ b ρ, w i j) :=
        Finset.sum_le_sum fun i _ => below_radius_overlap_le R I s.point i δ₀ b ρ
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, NNReal.coe_add, add_mul, add_mul]
        exact add_le_add hShort hMiddle

end Kakeya.Ninety173
