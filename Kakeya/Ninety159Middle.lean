module

public import Kakeya.Ninety159Shells

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Kakeya.Ninety159

open Kakeya.Conditional Kakeya.Eighty4 Kakeya.Ninety109 Kakeya.Ninety152

/-- A bound on the number of contributing labels per shell controls the
overlap in the interval when `H` dyadic scales reach its upper endpoint. -/
theorem middle_overlap_le_of_shell_card
    {d : ℕ} {T B : Type*} [Fintype T] [DecidableEq T] [LinearOrder B]
    {μ : Measure (Kakeya.Space (d + 1))} {tubes : T → Set (Kakeya.Space (d + 1))}
    {m V} (s : CylinderLevel (B := B) μ tubes m V)
    (δ b ρ M : ℝ) (hδ : 0 < δ) (H : ℕ)
    (hTop : ρ ≤ (2 : ℝ) ^ H * δ)
    (hCard : ∀ i ∈ s.occupied, ∀ h < H,
      let r := (2 : ℝ) ^ h * δ
      let J := Ninety153.shellNeighbors s.occupied (membershipPattern tubes ∘ s.point)
        s.point i (max r (max δ b)) (min (2 * r) ρ)
      (J.card : ℝ) ≤ M) :
    (∑ i ∈ s.occupied, ∑ j ∈ middleNeighbors s.occupied s.point i δ b ρ,
      ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ)) ≤
      (2 * M) * (H : ℝ) *
        (dyadicScale (Fintype.card T) m * s.occupied.card) := by
  classical
  let R := s.occupied
  let I := membershipPattern tubes ∘ s.point
  let q := dyadicScale (Fintype.card T) m
  let r (h : ℕ) := (2 : ℝ) ^ h * δ
  let J (i : B) (h : ℕ) := Ninety153.shellNeighbors R I s.point i
    (max (r h) (max δ b)) (min (2 * r h) ρ)
  let w (i j : B) : ℝ := ((I i ∩ I j).card : ℝ)
  have hq : 0 < q := dyadicScale_pos _ _
  have hr_mono : Monotone r := fun _ _ h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hδ.le
  have hr_succ (h : ℕ) : r (h + 1) = 2 * r h := by
    simp only [r, pow_succ]
    ring
  have hShellMem (i j : B) (h : ℕ) : j ∈ J i h ↔
      j ∈ R ∧ i < j ∧ (I i ∩ I j).Nonempty ∧
        max (r h) (max δ b) ≤ dist (s.point i) (s.point j) ∧
        dist (s.point i) (s.point j) < min (2 * r h) ρ := by
    simp only [J, Ninety153.shellNeighbors, Finset.mem_filter]
  have hRow (i : B) (hi : i ∈ R) :
      (∑ j ∈ middleNeighbors R s.point i δ b ρ, w i j) ≤ (H : ℝ) * (M * (2 * q)) := by
    let mid := middleNeighbors R s.point i δ b ρ
    have hPartition : mid.filter (fun j => (I i ∩ I j).Nonempty) =
        (Finset.range H).biUnion (J i) := by
      ext j
      simp only [mid, middleNeighbors, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨hj, hij, hlo, hhi⟩, hI⟩
        have hδD := (le_max_left δ b).trans hlo
        obtain ⟨h, hlow, hupp⟩ := exists_nat_pow_near
          ((le_div_iff₀ hδ).2 (by simpa using hδD)) (by norm_num : 1 < (2 : ℝ))
        have hlow' : r h ≤ dist (s.point i) (s.point j) := (le_div_iff₀ hδ).1 hlow
        have hupp' : dist (s.point i) (s.point j) < 2 * r h := by
          rw [← hr_succ]
          exact (div_lt_iff₀ hδ).1 hupp
        have hh : h < H := by
          by_contra! hH
          exact (not_lt_of_ge (hTop.trans ((hr_mono hH).trans hlow'))) hhi
        exact ⟨h, hh, (hShellMem i j h).2 ⟨hj, hij, hI, max_le hlow' hlo, lt_min hupp' hhi⟩⟩
      · rintro ⟨h, _, hj⟩
        obtain ⟨hjR, hij, hI, hlo, hhi⟩ := (hShellMem i j h).1 hj
        exact ⟨⟨hjR, hij, (le_max_right _ _).trans hlo, hhi.trans_le (min_le_right _ _)⟩, hI⟩
    have hDisjoint : Set.PairwiseDisjoint (↑(Finset.range H) : Set ℕ) (J i) := by
      have hDisjointLt (h k : ℕ) (hhk : h < k) : Disjoint (J i h) (J i k) := by
        apply Finset.disjoint_left.mpr
        intro j hjh hjk
        have hhi := ((hShellMem i j h).1 hjh).2.2.2.2.trans_le (min_le_left _ _)
        have hlo := (le_max_left _ _).trans ((hShellMem i j k).1 hjk).2.2.2.1
        rw [← hr_succ] at hhi
        exact (not_lt_of_ge ((hr_mono (Nat.succ_le_of_lt hhk)).trans hlo)) hhi
      intro h _ k _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hDisjointLt h k hlt
      · exact (hDisjointLt k h hgt).symm
    have hWeightFilter : (∑ j ∈ mid.filter (fun j => (I i ∩ I j).Nonempty), w i j) =
        ∑ j ∈ mid, w i j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : (I i ∩ I j).Nonempty
      · simp [hj]
      · simp [w, Finset.not_nonempty_iff_eq_empty.mp hj]
    calc
      _ = ∑ h ∈ Finset.range H, ∑ j ∈ J i h, w i j := by
        rw [← hWeightFilter, hPartition, Finset.sum_biUnion hDisjoint]
      _ ≤ ∑ _h ∈ Finset.range H, M * (2 * q) := by
        apply Finset.sum_le_sum
        intro h hh
        calc
          _ ≤ ∑ _j ∈ J i h, 2 * q :=
            Finset.sum_le_sum fun _ _ => (s.overlap_card_lt hi).le
          _ = ((J i h).card : ℝ) * (2 * q) := by simp
          _ ≤ M * (2 * q) :=
            mul_le_mul_of_nonneg_right (hCard i hi h (Finset.mem_range.mp hh))
              (mul_nonneg (by norm_num) hq.le)
      _ = _ := by simp
  calc
    _ ≤ ∑ _i ∈ R, (H : ℝ) * (M * (2 * q)) := Finset.sum_le_sum hRow
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, q, R]
      ring

/-- Shell-scale separation controls the overlap in the middle interval. -/
theorem middle_overlap_le
    {d : ℕ} {T B : Type*} [Fintype T] [DecidableEq T] [LinearOrder B]
    {μ : Measure (Kakeya.Space (d + 1))} {tubes : T → Set (Kakeya.Space (d + 1))}
    {m V} (s : CylinderLevel (B := B) μ tubes m V)
    (δ b ρ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) (H : ℕ)
    (hTop : ρ ≤ (2 : ℝ) ^ H * δ)
    (hSep : ∀ i ∈ s.occupied, ∀ h < H,
      let r := (2 : ℝ) ^ h * δ
      let J := Ninety153.shellNeighbors s.occupied (membershipPattern tubes ∘ s.point)
        s.point i (max r (max δ b)) (min (2 * r) ρ)
      ∀ j ∈ J, ∀ l ∈ J, j ≠ l → c * r ≤ dist (s.point j) (s.point l)) :
    (∑ i ∈ s.occupied, ∑ j ∈ middleNeighbors s.occupied s.point i δ b ρ,
      ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ)) ≤
      (2 * (1 + 4 / c) ^ (d + 1)) * (H : ℝ) *
        (dyadicScale (Fintype.card T) m * s.occupied.card) := by
  classical
  apply middle_overlap_le_of_shell_card s δ b ρ _ hδ H hTop
  intro i hi h hh
  dsimp only
  apply shell_card_le _ s.point (s.point i) c ((2 : ℝ) ^ h * δ) hc (by positivity)
  · intro j hj
    rw [dist_comm]
    have hlt := (Finset.mem_filter.mp hj).2.2.2.2
    exact (hlt.trans_le (min_le_left _ _)).le
  · exact hSep i hi h hh

end Kakeya.Ninety159
