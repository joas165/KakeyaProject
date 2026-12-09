module
public import Kakeya.Ninety153Volume

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace Kakeya.Ninety153

open Kakeya.Conditional Kakeya.Eighty4 Kakeya.Ninety109 Kakeya.Ninety152

noncomputable def shortCutoff (δ σ q : ℝ) (d : ℕ) : ℝ :=
  min (cylinderRadius σ q d) (δ * q ^ (1 / (d : ℝ)))

/-- Later labels with positive common incidence in a half-open distance interval. -/
noncomputable def shellNeighbors {X T B : Type*} [MetricSpace X] [DecidableEq T]
    [LinearOrder B] (R : Finset B) (I : B → Finset T) (x : B → X)
    (i : B) (r upper : ℝ) : Finset B := by
  classical
  exact R.filter fun j => i < j ∧ (I i ∩ I j).Nonempty ∧
    r ≤ dist (x i) (x j) ∧ dist (x i) (x j) < upper

/-- The two short-distance intervals left over from the dyadic shells. -/
noncomputable def residualNeighbors {X B : Type*} [MetricSpace X] [LinearOrder B]
    (R : Finset B) (x : B → X) (i : B) (δ b ρ : ℝ) : Finset B := by
  classical
  exact R.filter fun j => i < j ∧
    (dist (x i) (x j) < min δ ρ ∨ b ≤ dist (x i) (x j) ∧ dist (x i) (x j) < ρ)

/-- The geometric assumptions from Steps 8 and 9 on the actual representatives. -/
structure SeparatedCylinderShells {d : ℕ} {T B : Type*}
    [Fintype T] [DecidableEq T] [LinearOrder B]
    {μ : Measure (Kakeya.Space (d + 1))} {tubes : T → Set (Kakeya.Space (d + 1))}
    {m V} (s : CylinderLevel (B := B) μ tubes m V)
    (δ σ c residualConstant : ℝ) : Prop where
  short_sep :
    let b := shortCutoff δ σ (dyadicScale (Fintype.card T) m) d
    ∀ i ∈ s.occupied, ∀ h : ℕ,
      let r := (2 : ℝ) ^ h * δ
      let J := shellNeighbors s.occupied (membershipPattern tubes ∘ s.point) s.point i r
        (min (2 * r) b)
      ∀ j ∈ J, ∀ l ∈ J, j ≠ l → c * r ≤ dist (s.point j) (s.point l)
  long_sep :
    let ρ := cylinderRadius σ (dyadicScale (Fintype.card T) m) d
    ∀ i ∈ s.occupied, ∀ h : ℕ,
      let r := (2 : ℝ) ^ h * ρ
      let J := shellNeighbors s.occupied (membershipPattern tubes ∘ s.point) s.point i r (2 * r)
      ∀ j ∈ J, ∀ l ∈ J, j ≠ l → c * r ≤ dist (s.point j) (s.point l)
  residual :
    let q := dyadicScale (Fintype.card T) m
    let ρ := cylinderRadius σ q d
    let b := shortCutoff δ σ q d
    (∑ i ∈ s.occupied, ∑ j ∈ residualNeighbors s.occupied s.point i δ b ρ,
      ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ)) ≤
      residualConstant * ((Nat.log 2 (Fintype.card T) + 1 : ℕ) : ℝ) *
        (q * s.occupied.card)

noncomputable def shellOverlapConstant (d : ℕ) (σ c pairConstant residualConstant : ℝ≥0) : ℝ≥0 :=
  residualConstant + (1 + 4 / c) ^ (d + 1) * (2 + 2 * (pairConstant / σ ^ d))

noncomputable def shellOverlapConstantAtCutoff (d extra : ℕ)
    (σ c pairConstant residualConstant : ℝ≥0) : ℝ≥0 :=
  residualConstant + (1 + 4 / c) ^ (d + 1) * (2 + 2 * extra + 2 * (pairConstant / σ ^ d))

private theorem exists_dyadic_shell {r D : ℝ} (hr : 0 < r) (hD : r ≤ D) :
    ∃ h : ℕ, (2 : ℝ) ^ h * r ≤ D ∧ D < 2 * ((2 : ℝ) ^ h * r) := by
  obtain ⟨h, hlo, hhi⟩ := exists_nat_pow_near
    ((le_div_iff₀ hr).2 (by simpa using hD)) (by norm_num : 1 < (2 : ℝ))
  refine ⟨h, (le_div_iff₀ hr).1 hlo, ?_⟩
  have hhi' := (div_lt_iff₀ hr).1 hhi
  rw [pow_succ] at hhi'
  linarith

/-- Sum the short and long shells for a cutoff bounded by `δ * (2 ^ extra * q)`.
The residual budget covers pairs in either interval omitted by the shell ranges. -/
theorem overlap_of_shells_at_cutoff
    {d : ℕ} {T B : Type*} [Fintype T] [DecidableEq T] [LinearOrder B]
    {μ : Measure (Kakeya.Space (d + 1))} {tubes : T → Set (Kakeya.Space (d + 1))}
    {m V} (s : CylinderLevel (B := B) μ tubes m V)
    (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ)
    (σ c D₀ C₀ : ℝ≥0) (hσ : 0 < σ) (hc : 0 < c)
    (b : ℝ)
    (extra L : ℕ) (hL : 1 ≤ L) (hmL : m.val ≤ L)
    (hb : b ≤ δ * ((2 : ℝ) ^ extra * dyadicScale (Fintype.card T) m))
    (hShort : ∀ i ∈ s.occupied, ∀ h : ℕ,
      let r := (2 : ℝ) ^ h * δ
      let J := shellNeighbors s.occupied (membershipPattern tubes ∘ s.point) s.point i r
        (min (2 * r) b)
      ∀ j ∈ J, ∀ l ∈ J, j ≠ l → c * r ≤ dist (s.point j) (s.point l))
    (hLongSep :
      let ρ := cylinderRadius σ (dyadicScale (Fintype.card T) m) d
      ∀ i ∈ s.occupied, ∀ h : ℕ,
        let r := (2 : ℝ) ^ h * ρ
        let J := shellNeighbors s.occupied (membershipPattern tubes ∘ s.point) s.point i r (2 * r)
        ∀ j ∈ J, ∀ l ∈ J, j ≠ l → c * r ≤ dist (s.point j) (s.point l))
    (hResidual :
      let q := dyadicScale (Fintype.card T) m
      let ρ := cylinderRadius σ q d
      (∑ i ∈ s.occupied, ∑ j ∈ residualNeighbors s.occupied s.point i δ b ρ,
        ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ)) ≤
        (C₀ : ℝ) * (L : ℝ) * (q * s.occupied.card))
    (hPair : ∀ i ∈ s.occupied, ∀ j ∈ s.occupied, 0 < dist (s.point i) (s.point j) →
      ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ) ≤
        (D₀ : ℝ) / dist (s.point i) (s.point j) ^ d) :
    GlobalOrderedOverlapBound
      (shellOverlapConstantAtCutoff d extra σ c D₀ C₀ * L : ℝ≥0)
      s.occupied (membershipPattern tubes ∘ s.point) := by
  classical
  let R := s.occupied
  let I := membershipPattern tubes ∘ s.point
  let q := dyadicScale (Fintype.card T) m
  let ρ := cylinderRadius σ q d
  let M : ℝ := (1 + 4 / (c : ℝ)) ^ (d + 1)
  let A : ℝ := (D₀ : ℝ) / (σ : ℝ) ^ d
  let shortCount := extra + m.val
  have hq : 0 < q := dyadicScale_pos _ _
  have hρ : 0 < ρ := div_pos (by exact_mod_cast hσ) (Real.rpow_pos_of_pos hq _)
  have hbδq : b ≤ (2 : ℝ) ^ shortCount * δ := by
    rw [show (2 : ℝ) ^ shortCount * δ = δ * ((2 : ℝ) ^ extra * q) by
      rw [show shortCount = extra + m.val from rfl, pow_add, mul_comm, show (2 : ℝ) ^ m.val = q from rfl]]
    exact hb
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hmL' : (m.val : ℝ) ≤ L := by exact_mod_cast hmL
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hσR : 0 < (σ : ℝ) := by exact_mod_cast hσ
  have hρpow : ρ ^ d = (σ : ℝ) ^ d / q := cylinderRadius_pow d σ hq hd
  let distanceBudget := ∑ i ∈ R, ∑ j ∈ R, dist (s.point i) (s.point j)
  have hDistance (i : B) (hi : i ∈ R) (j : B) (hj : j ∈ R) :
      dist (s.point i) (s.point j) ≤ distanceBudget := by
    calc
      _ ≤ ∑ j' ∈ R, dist (s.point i) (s.point j') :=
        Finset.single_le_sum (fun _ _ => dist_nonneg) hj
      _ ≤ _ := Finset.single_le_sum (s := R)
        (f := fun i' => ∑ j' ∈ R, dist (s.point i') (s.point j'))
        (fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg) hi
  obtain ⟨H, hH⟩ := pow_unbounded_of_one_lt (distanceBudget / ρ) (by norm_num : 1 < (2 : ℝ))
  let radius (h : ℕ) := if h < shortCount then (2 : ℝ) ^ h * δ else (2 : ℝ) ^ (h - shortCount) * ρ
  let J (i : B) (h : ℕ) := shellNeighbors R I s.point i (radius h)
    (if h < shortCount then min (2 * radius h) b else 2 * radius h)
  let residual (i : B) := residualNeighbors R s.point i δ b ρ
  let w (h : ℕ) := if h < shortCount then 2 * q else A * q * ((1 : ℝ) / 2) ^ ((h - shortCount) * d)
  have hr (h : ℕ) : 0 < radius h := by
    dsimp [radius]
    split <;> positivity
  have hw (h : ℕ) : 0 ≤ w h := by
    dsimp [w]
    split <;> positivity
  have hWeights : ∑ h ∈ Finset.range (shortCount + H), w h ≤
      (2 + 2 * extra + 2 * A) * q * L := by
    rw [Finset.sum_range_add]
    have hs : (∑ h ∈ Finset.range shortCount, w h) = (shortCount : ℝ) * (2 * q) := by
      rw [show (∑ h ∈ Finset.range shortCount, w h) = ∑ _h ∈ Finset.range shortCount, 2 * q from
        Finset.sum_congr rfl fun h hh => ite_eq_left (Finset.mem_range.mp hh)]
      simp
    have hl : (∑ h ∈ Finset.range H, w (shortCount + h)) ≤ 2 * (A * q) := by
      have hlong (h : ℕ) : w (shortCount + h) = A * q * ((1 : ℝ) / 2) ^ (h * d) := by
        have hh : ¬ shortCount + h < shortCount := by omega
        simp only [w, ite_eq_right hh, Nat.add_sub_cancel_left]
      simp_rw [hlong]
      exact long_shell_weights_le (Finset.range H) d hd (A * q) (mul_nonneg hA hq.le)
    rw [hs]
    have hCount : (shortCount : ℝ) ≤ (1 + (extra : ℝ)) * L := by
      change ((extra + m.val : ℕ) : ℝ) ≤ _
      rw [Nat.cast_add]
      have hExtra := mul_le_mul_of_nonneg_left hL' (Nat.cast_nonneg extra : (0 : ℝ) ≤ extra)
      calc
        _ ≤ (extra : ℝ) * L + L := add_le_add (by simpa only [mul_one] using hExtra) hmL'
        _ = _ := by ring
    have hs' := mul_le_mul_of_nonneg_right hCount (show 0 ≤ 2 * q by positivity)
    have hl' := mul_le_mul_of_nonneg_left hL' (show 0 ≤ 2 * (A * q) by positivity)
    calc
      _ ≤ (1 + (extra : ℝ)) * L * (2 * q) + 2 * (A * q) * L :=
        add_le_add hs' (hl.trans (by simpa only [mul_one] using hl'))
      _ = _ := by ring
  apply s.overlap_of_separated_shells (Finset.range (shortCount + H)) J residual radius w c
    (by exact_mod_cast hc) _ (fun h _ => hr h) (fun h _ => hw h)
  · intro i _ h _ j hj
    have hlt := (Finset.mem_filter.mp (show j ∈ J i h from hj)).2.2.2.2
    rw [dist_comm]
    split at hlt
    · exact (hlt.trans_le (min_le_left _ _)).le
    · exact hlt.le
  · intro i hi h _ j hj l hl hjl
    by_cases hh : h < shortCount
    · simpa only [radius, ite_eq_left hh] using
        hShort i hi h j (by simpa only [J, radius, ite_eq_left hh] using hj)
          l (by simpa only [J, radius, ite_eq_left hh] using hl) hjl
    · simpa only [radius, ite_eq_right hh] using
        hLongSep i hi (h - shortCount) j (by simpa only [J, radius, ite_eq_right hh] using hj)
          l (by simpa only [J, radius, ite_eq_right hh] using hl) hjl
  · intro i hi j hj hij hI
    let distIJ := dist (s.point i) (s.point j)
    by_cases hLong : ρ ≤ distIJ
    · obtain ⟨h, hlo, hhi⟩ := exists_dyadic_shell hρ hLong
      have hLt : h < H := by
        by_contra! hge
        have hLow := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge) hρ.le
        have hUp := (div_lt_iff₀ hρ).1 hH
        exact (not_lt_of_ge (hLow.trans hlo)) ((hDistance i hi j hj).trans_lt hUp)
      have hh : ¬ shortCount + h < shortCount := by omega
      refine Or.inr ⟨shortCount + h, Finset.mem_range.mpr (by omega), ?_⟩
      have hj' : j ∈ shellNeighbors R I s.point i ((2 : ℝ) ^ h * ρ)
          (2 * ((2 : ℝ) ^ h * ρ)) :=
        Finset.mem_filter.mpr ⟨hj, hij, hI, hlo, hhi⟩
      simpa only [J, radius, ite_eq_right hh, Nat.add_sub_cancel_left] using hj'
    · have hlt : distIJ < ρ := lt_of_not_ge hLong
      by_cases hBelow : distIJ < δ
      · exact Or.inl (Finset.mem_filter.mpr ⟨hj, hij, Or.inl (lt_min hBelow hlt)⟩)
      by_cases hAbove : b ≤ distIJ
      · exact Or.inl (Finset.mem_filter.mpr ⟨hj, hij, Or.inr ⟨hAbove, hlt⟩⟩)
      obtain ⟨h, hlo, hhi⟩ := exists_dyadic_shell hδ (le_of_not_gt hBelow)
      have hh : h < shortCount := by
        by_contra! hge
        have hLow := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge) hδ.le
        exact (not_lt_of_ge (hLow.trans hlo)) ((lt_of_not_ge hAbove).trans_le hbδq)
      refine Or.inr ⟨h, Finset.mem_range.mpr (by omega), ?_⟩
      have hj' : j ∈ shellNeighbors R I s.point i ((2 : ℝ) ^ h * δ)
          (min (2 * ((2 : ℝ) ^ h * δ)) b) :=
        Finset.mem_filter.mpr ⟨hj, hij, hI, hlo, lt_min hhi (lt_of_not_ge hAbove)⟩
      simpa only [J, radius, ite_eq_left hh] using hj'
  · intro i hi h _ j hj
    by_cases hh : h < shortCount
    · simpa only [w, ite_eq_left hh] using (s.overlap_card_lt (j := j) hi).le
    · obtain ⟨hjR, _, _, hlow, _⟩ := Finset.mem_filter.mp (show j ∈ J i h from hj)
      have he : (D₀ : ℝ) / radius h ^ d = w h := by
        simp only [radius, w, ite_eq_right hh, mul_pow, ← pow_mul, hρpow, A, div_pow, one_pow]
        field_simp [hq.ne', hσR.ne']
      refine (hPair i hi j hjR ((hr h).trans_le hlow)).trans ?_
      rw [← he]
      exact div_le_div_of_nonneg_left D₀.coe_nonneg (pow_pos (hr h) _)
        (pow_le_pow_left₀ (hr h).le hlow _)
  · have hS := mul_le_mul_of_nonneg_left hWeights
      (mul_nonneg (Nat.cast_nonneg R.card) hM)
    have hK : ((shellOverlapConstantAtCutoff d extra σ c D₀ C₀ * L : ℝ≥0) : ℝ) =
        ((C₀ : ℝ) + M * (2 + 2 * extra + 2 * A)) * L := by
      simp [shellOverlapConstantAtCutoff, M, A]
    rw [hK]
    calc
      _ ≤ (C₀ : ℝ) * L * (q * R.card) +
          ((R.card : ℝ) * M) * ((2 + 2 * extra + 2 * A) * q * L) := by
        rw [← mul_assoc]
        exact add_le_add hResidual hS
      _ = _ := by ring

/-- The two shell ranges and their total budget follow from the distance cutoffs,
the band multiplicity, and the per-pair inverse-distance bound. -/
theorem overlap_of_manuscript_shells
    {d : ℕ} {T B : Type*} [Fintype T] [DecidableEq T] [LinearOrder B]
    {μ : Measure (Kakeya.Space (d + 1))} {tubes : T → Set (Kakeya.Space (d + 1))}
    {m V} (s : CylinderLevel (B := B) μ tubes m V)
    (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ)
    (σ c D₀ C₀ : ℝ≥0) (hσ : 0 < σ) (hc : 0 < c)
    (shells : SeparatedCylinderShells s δ σ c C₀)
    (hPair : ∀ i ∈ s.occupied, ∀ j ∈ s.occupied, 0 < dist (s.point i) (s.point j) →
      ((membershipPattern tubes (s.point i) ∩ membershipPattern tubes (s.point j)).card : ℝ) ≤
        (D₀ : ℝ) / dist (s.point i) (s.point j) ^ d) :
    GlobalOrderedOverlapBound
      (shellOverlapConstant d σ c D₀ C₀ * (Nat.log 2 (Fintype.card T) + 1 : ℕ) : ℝ≥0)
      s.occupied (membershipPattern tubes ∘ s.point) := by
  let q := dyadicScale (Fintype.card T) m
  let b := shortCutoff δ σ q d
  have hqOne : 1 ≤ q := one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ))
  have hb : b ≤ δ * ((2 : ℝ) ^ (0 : ℕ) * q) := by
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rw [pow_zero, one_mul]
    exact (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_one_le hqOne ((div_le_iff₀ (by linarith)).2 (by linarith))) hδ.le)
  have h := overlap_of_shells_at_cutoff s hd δ hδ σ c D₀ C₀ hσ hc b
    0 (Nat.log 2 (Fintype.card T) + 1) (by omega) (Nat.le_of_lt m.isLt) hb
    shells.short_sep shells.long_sep shells.residual hPair
  simpa only [shellOverlapConstantAtCutoff, shellOverlapConstant, Nat.cast_zero, mul_zero, add_zero]
    using h

end Kakeya.Ninety153
