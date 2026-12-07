module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Kakeya.Ninety159

private theorem closedBall_cover_iterate {X : Type*} [MetricSpace X] (C : ℕ)
    (hCover : ∀ (x : X) (s : ℝ), 0 < s → ∃ A : Finset X, A.card ≤ C ∧
      Metric.closedBall x (2 * s) ⊆ ⋃ a ∈ A, Metric.closedBall a s)
    (s : ℝ) (hs : 0 < s) (m : ℕ) (x : X) :
    ∃ A : Finset X, A.card ≤ C ^ m ∧
      Metric.closedBall x ((2 : ℝ) ^ m * s) ⊆ ⋃ a ∈ A, Metric.closedBall a s := by
  classical
  induction m generalizing x with
  | zero =>
    refine ⟨{x}, by simp, ?_⟩
    intro y hy
    simpa using hy
  | succ m ih =>
    obtain ⟨B, hB, hBcover⟩ := hCover x ((2 : ℝ) ^ m * s) (by positivity)
    choose A hA hAcover using ih
    refine ⟨B.biUnion A, ?_, ?_⟩
    · calc
        (B.biUnion A).card ≤ ∑ b ∈ B, (A b).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ B, C ^ m := Finset.sum_le_sum fun b _ => hA b
        _ = B.card * C ^ m := by simp
        _ ≤ C ^ (m + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ hB
    · intro y hy
      have hy' : y ∈ Metric.closedBall x (2 * (2 ^ m * s)) := by
        simpa only [pow_succ', mul_assoc] using hy
      obtain ⟨b, hb, hyb⟩ : ∃ b ∈ B, y ∈ Metric.closedBall b (2 ^ m * s) := by
        simpa only [Set.mem_iUnion, exists_prop] using hBcover hy'
      obtain ⟨a, ha, hya⟩ : ∃ a ∈ A b, y ∈ Metric.closedBall a s := by
        simpa only [Set.mem_iUnion, exists_prop] using hAcover b hyb
      exact Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨Finset.mem_biUnion.2 ⟨b, hb, ha⟩, hya⟩⟩

/-- In the manuscript's shell, each ball in the iterated cover contains at most one
separated point. The strict diameter inequality determines the number of iterations. -/
theorem shell_card_le_of_doubling {X I : Type*} [MetricSpace X] (C : ℕ)
    (hCover : ∀ (x : X) (s : ℝ), 0 < s → ∃ A : Finset X, A.card ≤ C ∧
      Metric.closedBall x (2 * s) ⊆ ⋃ a ∈ A, Metric.closedBall a s)
    (J : Finset I) (point : I → X) (root : X) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hNear : ∀ j ∈ J, dist (point j) root ≤ 2 * r)
    (hSep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → c * r ≤ dist (point i) (point j)) :
    J.card ≤ C ^ (⌊Real.logb 2 (4 / c)⌋₊ + 1) := by
  classical
  let m := ⌊Real.logb 2 (4 / c)⌋₊ + 1
  let s := 2 * r / (2 : ℝ) ^ m
  have hs : 0 < s := by dsimp [s]; positivity
  have hDiameter : 2 * s < c * r := by
    have hlog : Real.logb 2 (4 / c) < (m : ℝ) := by
      simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.logb 2 (4 / c))
    have hpow : 4 / c < (2 : ℝ) ^ m := by
      rw [← Real.rpow_natCast]
      exact (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).1 hlog
    have hscale := (div_lt_iff₀ hc).1 hpow
    have hscale' := mul_lt_mul_of_pos_right hscale hr
    have hpos : 0 < (2 : ℝ) ^ m := by positivity
    dsimp [s]
    rw [← mul_div_assoc, div_lt_iff₀ hpos]
    convert hscale' using 1 <;> ring
  obtain ⟨A, hA, hAcover⟩ := closedBall_cover_iterate C hCover s hs m root
  have hRadius : (2 : ℝ) ^ m * s = 2 * r := by
    dsimp [s]
    field_simp
  rw [hRadius] at hAcover
  have hAssign : ∀ j ∈ J, ∃ a ∈ A, dist (point j) a ≤ s := by
    intro j hj
    simpa only [Set.mem_iUnion, exists_prop, Metric.mem_closedBall] using
      hAcover (Metric.mem_closedBall.2 (hNear j hj))
  let assignment (j : I) := if hj : j ∈ J then (hAssign j hj).choose else root
  have hAssignment (j : I) (hj : j ∈ J) : assignment j ∈ A ∧ dist (point j) (assignment j) ≤ s := by
    simpa only [assignment, dite_eq_left hj] using (hAssign j hj).choose_spec
  refine (Finset.card_le_card_of_injOn assignment (fun j hj => (hAssignment j hj).1) ?_).trans hA
  intro i hi j hj hij
  by_contra hne
  have hi' := (hAssignment i hi).2
  have hj' := (hAssignment j hj).2
  rw [← hij, dist_comm (point j)] at hj'
  have htri := dist_triangle (point i) (assignment i) (point j)
  linarith [hSep i hi j hj hne]

/-- Disjoint balls around the points of a Euclidean shell fit outside the
inner ball, giving the annular volume bound in the manuscript. -/
theorem euclidean_shell_card_le {k : ℕ} {I : Type*}
    (J : Finset I) (point : I → EuclideanSpace ℝ (Fin (k + 1)))
    (root : EuclideanSpace ℝ (Fin (k + 1)))
    {c r : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hr : 0 < r)
    (hFar : ∀ j ∈ J, r ≤ dist (point j) root)
    (hNear : ∀ j ∈ J, dist (point j) root ≤ 2 * r)
    (hSep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → c * r ≤ dist (point i) (point j)) :
    (J.card : ℝ) ≤ (4 / c + 1) ^ (k + 1) - (2 / c - 1) ^ (k + 1) := by
  classical
  let s := c * r / 2
  let inner := r - s
  let outer := 2 * r + s
  have hs : 0 < s := by dsimp [s]; positivity
  have hi : 0 < inner := by
    have hcr := mul_le_mul_of_nonneg_right hc₁ hr.le
    dsimp [inner, s]
    linarith
  have ho : 0 < outer := by dsimp [outer]; positivity
  let U := ⋃ i ∈ J, Metric.ball (point i) s
  let μ : Measure (EuclideanSpace ℝ (Fin (k + 1))) := volume
  let κ := μ.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
  have hκ : 0 < κ := by
    apply ENNReal.toReal_pos ?_ measure_ball_lt_top.ne
    exact (Metric.isOpen_ball.measure_pos μ
      ⟨0, Metric.mem_ball_self (by norm_num)⟩).ne'
  have hVolume (x : EuclideanSpace ℝ (Fin (k + 1))) (a : ℝ) (ha : 0 < a) :
      μ.real (Metric.ball x a) = a ^ (k + 1) * κ := by
    change (μ (Metric.ball x a)).toReal = _
    rw [Measure.addHaar_ball_of_pos μ x ha, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp [κ, measureReal_def]
  have hBalls : (↑J : Set I).PairwiseDisjoint (fun i => Metric.ball (point i) s) := by
    intro i hi' j hj' hij
    apply Set.disjoint_left.2
    intro x hxi hxj
    have hxi' := Metric.mem_ball.1 hxi
    have hxj' := Metric.mem_ball.1 hxj
    rw [dist_comm] at hxi'
    have ht := dist_triangle (point i) x (point j)
    have hd := hSep i hi' j hj' hij
    dsimp [s] at hxi' hxj'
    linarith
  have hOuter : U ⊆ Metric.ball root outer := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ : ∃ j ∈ J, x ∈ Metric.ball (point j) s := by
      simpa only [U, Set.mem_iUnion, exists_prop] using hx
    apply Metric.mem_ball.2
    have h := dist_triangle x (point j) root
    have hxj' := Metric.mem_ball.1 hxj
    dsimp [outer]
    linarith [hNear j hj]
  have hDisjoint : Disjoint U (Metric.ball root inner) := by
    apply Set.disjoint_left.2
    intro x hx hxi
    obtain ⟨j, hj, hxj⟩ : ∃ j ∈ J, x ∈ Metric.ball (point j) s := by
      simpa only [U, Set.mem_iUnion, exists_prop] using hx
    have hxj' := Metric.mem_ball.1 hxj
    rw [dist_comm] at hxj'
    have hxi' := Metric.mem_ball.1 hxi
    have h := dist_triangle (point j) x root
    dsimp [inner] at hxi'
    linarith [hFar j hj]
  have hInner : Metric.ball root inner ⊆ Metric.ball root outer := by
    apply Metric.ball_subset_ball
    dsimp [inner, outer]
    linarith
  have hFiniteU : μ U ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hOuter)
  have hMassU : μ.real U = (J.card : ℝ) * (s ^ (k + 1) * κ) := by
    change μ.real (⋃ i ∈ J, Metric.ball (point i) s) = _
    rw [measureReal_biUnion_finset hBalls (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne)]
    simp [hVolume _ _ hs]
  have hMass := measureReal_mono (μ := μ) (Set.union_subset hOuter hInner) measure_ball_lt_top.ne
  rw [measureReal_union hDisjoint measurableSet_ball hFiniteU measure_ball_lt_top.ne, hMassU,
    hVolume root inner hi, hVolume root outer ho] at hMass
  have hCancel : (J.card : ℝ) * s ^ (k + 1) + inner ^ (k + 1) ≤ outer ^ (k + 1) := by
    apply (mul_le_mul_iff_of_pos_right hκ).mp
    simpa only [add_mul, mul_assoc] using hMass
  have hRatioOuter : outer / s = 4 / c + 1 := by
    dsimp [outer, s]
    field_simp [hc.ne', hr.ne']
    ring
  have hRatioInner : inner / s = 2 / c - 1 := by
    dsimp [inner, s]
    field_simp [hc.ne', hr.ne']
  have hc' : (J.card : ℝ) ≤ (outer ^ (k + 1) - inner ^ (k + 1)) / s ^ (k + 1) :=
    (le_div_iff₀ (pow_pos hs _)).2 (le_sub_iff_add_le.2 hCancel)
  rwa [sub_div, ← div_pow, ← div_pow, hRatioOuter, hRatioInner] at hc'

end Kakeya.Ninety159
