module

public import Kakeya.Ninety21QuantitativeCapPacking
public import Mathlib.Analysis.Normed.Lp.ProdLp

@[expose] public section

namespace Kakeya.Ninety109

open Kakeya.Ninety21

/-- The distance between two pieces is the infimum of their pointwise distances. -/
noncomputable def pieceDistance {X : Type*} [MetricSpace X] (P Q : Set X) : ℝ :=
  sInf {r | ∃ x ∈ P, ∃ y ∈ Q, dist x y = r}

open Classical in
/-- The row count in the manuscript's short-distance incidence overlap lemma.
The common axial set only needs to be nonempty. The ambient product has the
Euclidean metric and the packing takes place in its transverse factor. -/
theorem short_distance_cylinder_count {L : Type*} [LinearOrder L] {d : ℕ}
    (R : Finset L) (A : Set ℝ) (hA : A.Nonempty) (center : L → Space (d + 1))
    (P : L → Set (WithLp 2 (ℝ × Space (d + 1)))) (δ ρ t : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t)
    (hdisj : ∀ i ∈ R, ∀ j ∈ R, i ≠ j →
      Disjoint (A ×ˢ Metric.ball (center i) ρ) (A ×ˢ Metric.ball (center j) ρ))
    (hP : ∀ i ∈ R, ∀ x ∈ P i, x.snd ∈ Metric.ball (center i) (3 * ρ))
    (hne : ∀ i ∈ R, (P i).Nonempty) (hρ : 0 < ρ) (i : L) (hi : i ∈ R) :
    ((R.filter fun j => i < j ∧ δ ≤ pieceDistance (P i) (P j) ∧
      pieceDistance (P i) (P j) ≤ t).card : ℝ) ≤ (7 + t / ρ) ^ (d + 1) := by
  let J := R.filter fun j => i < j ∧ δ ≤ pieceDistance (P i) (P j) ∧
    pieceDistance (P i) (P j) ≤ t
  have hsep (j) (hj : j ∈ J) (k) (hk : k ∈ J) (hjk : j ≠ k) :
      2 * ρ ≤ dist (center j) (center k) := by
    by_contra! h
    obtain ⟨a, ha⟩ := hA
    have hleft : midpoint ℝ (center j) (center k) ∈ Metric.ball (center j) ρ := by
      rw [Metric.mem_ball, dist_midpoint_left, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      linarith
    have hright : midpoint ℝ (center j) (center k) ∈ Metric.ball (center k) ρ := by
      rw [Metric.mem_ball, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      linarith
    exact (Set.disjoint_left.mp
      (hdisj j (Finset.mem_filter.mp hj).1 k (Finset.mem_filter.mp hk).1 hjk))
      (a := (a, midpoint ℝ (center j) (center k))) ⟨ha, hleft⟩ ⟨ha, hright⟩
  have hcenter (j) (hj : j ∈ J) : ‖center j - center i‖ ≤ t + 6 * ρ := by
    obtain ⟨hjR, _, _, hjt⟩ := Finset.mem_filter.mp hj
    have hdist : dist (center j) (center i) - 6 * ρ ≤ pieceDistance (P i) (P j) := by
      apply le_csInf
      · obtain ⟨x, hx⟩ := hne i hi
        obtain ⟨y, hy⟩ := hne j hjR
        exact ⟨dist x y, x, hx, y, hy, rfl⟩
      · rintro _ ⟨x, hx, y, hy, rfl⟩
        have hx' := Metric.mem_ball.mp (hP i hi x hx)
        have hy' := Metric.mem_ball.mp (hP j hjR y hy)
        linarith [dist_triangle x.snd y.snd (center j),
          dist_triangle (center j) x.snd (center i), dist_comm x.snd (center j),
          WithLp.dist_snd_le x y]
    rw [← dist_eq_norm]
    linarith
  have ht : 0 < t := hδ.trans_le hδt
  have hpack := finite_euclidean_projected_packing (fun j => center j - center i) J
    (2 * ρ) (t + 6 * ρ) (by positivity) (by positivity)
    (fun j hj k hk hjk => by simpa only [dist_sub_right] using hsep j hj k hk hjk)
    hcenter
  have hratio : 1 + 2 * (t + 6 * ρ) / (2 * ρ) = 7 + t / ρ := by
    field_simp [hρ.ne']
    ring
  simpa only [hratio] using hpack

open Classical in
/-- Summing the row counts at radius `ρ` bounds the short-distance
contribution to the incidence overlap sum. -/
theorem short_distance_incidence_overlap {L T : Type*} [LinearOrder L] [DecidableEq T]
    {d : ℕ} (R : Finset L) (A : Set ℝ) (hA : A.Nonempty)
    (center : L → Space (d + 1)) (P : L → Set (WithLp 2 (ℝ × Space (d + 1))))
    (I : L → Finset T) (δ ρ : ℝ) (hδ : 0 < δ) (hδρ : δ ≤ ρ)
    (hdisj : ∀ i ∈ R, ∀ j ∈ R, i ≠ j →
      Disjoint (A ×ˢ Metric.ball (center i) ρ) (A ×ˢ Metric.ball (center j) ρ))
    (hP : ∀ i ∈ R, ∀ x ∈ P i, x.snd ∈ Metric.ball (center i) (3 * ρ))
    (hne : ∀ i ∈ R, (P i).Nonempty) :
    (∑ i ∈ R, ∑ j ∈ R.filter (fun j => i < j ∧ δ ≤ pieceDistance (P i) (P j) ∧
      pieceDistance (P i) (P j) ≤ ρ), ((I i ∩ I j).card : ℝ)) ≤
        8 ^ (d + 1) * ∑ i ∈ R, ((I i).card : ℝ) := by
  have hρ := hδ.trans_le hδρ
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  let J := R.filter fun j => i < j ∧ δ ≤ pieceDistance (P i) (P j) ∧
    pieceDistance (P i) (P j) ≤ ρ
  have hcard : (J.card : ℝ) ≤ 8 ^ (d + 1) := by
    simpa [div_self hρ.ne', show (7 : ℝ) + 1 = 8 by norm_num] using
      short_distance_cylinder_count R A hA center P δ ρ ρ hδ hδρ hdisj hP hne hρ i hi
  change (∑ j ∈ J, ((I i ∩ I j).card : ℝ)) ≤ _
  calc
    _ ≤ ∑ _j ∈ J, ((I i).card : ℝ) := by
      exact Finset.sum_le_sum fun j _ =>
        Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_left))
    _ = (J.card : ℝ) * (I i).card := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

end Kakeya.Ninety109
