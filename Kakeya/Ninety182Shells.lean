module

public import Kakeya.Ninety153Shells
public import Kakeya.Ninety182ShellPacking

@[expose] public section

open scoped BigOperators NNReal

namespace Kakeya.Ninety182

open Ninety109 (GlobalOrderedOverlapBound)
open Ninety153 (shellNeighbors)

/-- The `k`th fiber consists of later representatives at distances in
`[k * δ, (k + 1) * δ)` that share at least one tube with the root. -/
noncomputable def linearShellNeighbors {X T B : Type*} [MetricSpace X]
    [DecidableEq T] [LinearOrder B] (R : Finset B) (I : B → Finset T)
    (x : B → X) (δ : ℝ) (i : B) (k : ℕ) : Finset B :=
  shellNeighbors R I x i (k * δ) ((k + 1) * δ)

/-- The separation hypothesis used in Step 7 on the actual contributing fibers. -/
def LinearShellSeparation {X T B : Type*} [MetricSpace X] [DecidableEq T]
    [LinearOrder B] (R : Finset B) (I : B → Finset T) (x : B → X) (δ c : ℝ) : Prop :=
  ∀ i ∈ R, ∀ k : ℕ, 1 ≤ k →
    let J := linearShellNeighbors R I x δ i k
    ∀ j ∈ J, ∀ l ∈ J, j ≠ l → c * (k * δ) ≤ dist (x j) (x l)

/-- The uniform shell population times the two contributions to the overlap sum. -/
noncomputable def linearShellOverlapConstant (d : ℕ) (c D : ℝ≥0) : ℝ≥0 :=
  thinShellPackingConstant (d + 1) c * (2 + 2 * D)

private theorem inverse_power_le_difference {d : ℕ} (hd : 1 ≤ d)
    {u : ℝ} (hu : 1 ≤ u) :
    1 / u ^ (d + 1) ≤ 2 * (1 / u ^ d - 1 / (u + 1) ^ d) := by
  have huPos : 0 < u := by linarith
  have hRatio : 0 ≤ u / (u + 1) := by positivity
  have hRatioOne : u / (u + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hPower : (u / (u + 1)) ^ d ≤ u / (u + 1) := by
    simpa only [pow_one] using pow_le_pow_of_le_one hRatio hRatioOne hd
  have hInv : 1 / (u + 1) ^ d ≤ (u / (u + 1)) * (1 / u ^ d) := by
    calc
      _ = (u / (u + 1)) ^ d * (1 / u ^ d) := by
        rw [div_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hPower (by positivity)
  have hStep : 1 / u ≤ 2 / (u + 1) := by
    apply (div_le_div_iff₀ huPos (by positivity)).2
    linarith
  calc
    _ = (1 / u) * (1 / u ^ d) := by rw [pow_succ]; field_simp
    _ ≤ (2 / (u + 1)) * (1 / u ^ d) := mul_le_mul_of_nonneg_right hStep (by positivity)
    _ = 2 * (1 / u ^ d - (u / (u + 1)) * (1 / u ^ d)) := by field_simp; ring
    _ ≤ _ := by linarith

private theorem inverse_power_tail_le (d M H : ℕ) (hd : 1 ≤ d) :
    (∑ k ∈ Finset.range H, 1 / ((M : ℝ) + k + 1) ^ (d + 1)) ≤
      2 / ((M : ℝ) + 1) ^ d := by
  let g (k : ℕ) : ℝ := 1 / ((M : ℝ) + k + 1) ^ d
  calc
    _ ≤ ∑ k ∈ Finset.range H, 2 * (g k - g (k + 1)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      simpa only [g, Nat.cast_add, Nat.cast_one, add_assoc] using
        inverse_power_le_difference hd
          (le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg k)))
    _ = 2 * (g 0 - g H) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ 2 * g 0 := by
      have hNonneg : 0 ≤ g H := by unfold g; positivity
      linarith
    _ = _ := by simp [g, div_eq_mul_inv]

/-- Sum the multiplicity bound up to the scale `ρ`, and the two-point bound
after it. The inverse power tail follows by telescoping. -/
private theorem linear_shell_weights_le (d H : ℕ) (hd : 1 ≤ d)
    {δ q ρ : ℝ} (hδ : 0 < δ) (hq : 0 < q) (hρ : 0 < ρ)
    (hρpow : ρ ^ (d + 1) = q⁻¹) (D : ℝ≥0) :
    (∑ k ∈ Finset.range H, min (2 * q) ((D : ℝ) / (((k : ℝ) + 1) * δ) ^ (d + 1))) ≤
      (2 + 2 * (D : ℝ)) * q * (ρ / δ) := by
  let a := ρ / δ
  let M := ⌊a⌋₊
  let w (k : ℕ) := min (2 * q) ((D : ℝ) / (((k : ℝ) + 1) * δ) ^ (d + 1))
  have ha : 0 < a := div_pos hρ hδ
  have hM : (M : ℝ) ≤ a := Nat.floor_le ha.le
  have hNext : a ≤ (M : ℝ) + 1 := (Nat.lt_floor_add_one a).le
  have hSize : δ ^ (d + 1) * a ^ d * (q * a) = 1 := by
    calc
      _ = a ^ (d + 1) * δ ^ (d + 1) * q := by rw [pow_succ a d]; ring
      _ = 1 := by
        rw [show a ^ (d + 1) = ρ ^ (d + 1) / δ ^ (d + 1) from div_pow ..,
          div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne'), hρpow, inv_mul_cancel₀ hq.ne']
  have hHead : (∑ k ∈ Finset.range M, w k) ≤ 2 * q * a := by
    calc
      _ ≤ ∑ _k ∈ Finset.range M, 2 * q := Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = (M : ℝ) * (2 * q) := by simp
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hM (show 0 ≤ 2 * q by positivity)]
  have hTail : (∑ k ∈ Finset.range H, w (M + k)) ≤ 2 * (D : ℝ) * q * a := by
    let C : ℝ := (D : ℝ) / δ ^ (d + 1)
    calc
      _ ≤ ∑ k ∈ Finset.range H, C * (1 / ((M : ℝ) + k + 1) ^ (d + 1)) := by
        refine Finset.sum_le_sum fun k _ => (min_le_right _ _).trans_eq ?_
        simp only [C, Nat.cast_add, mul_pow]
        field_simp
      _ ≤ C * (2 / ((M : ℝ) + 1) ^ d) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (inverse_power_tail_le d M H hd) (by unfold C; positivity)
      _ ≤ C * (2 / a ^ d) := by
        apply mul_le_mul_of_nonneg_left _ (by unfold C; positivity)
        exact div_le_div_of_nonneg_left (by norm_num) (pow_pos ha _)
          (pow_le_pow_left₀ ha.le hNext _)
      _ = 2 * (D : ℝ) / (δ ^ (d + 1) * a ^ d) := by unfold C; rw [div_mul_div_comm]; ring
      _ = _ := by
        apply (div_eq_iff (by positivity : δ ^ (d + 1) * a ^ d ≠ 0)).2
        calc
          _ = 2 * (D : ℝ) * (δ ^ (d + 1) * a ^ d * (q * a)) := by rw [hSize, mul_one]
          _ = _ := by ring
  have hw (k : ℕ) : 0 ≤ w k := le_min (by positivity) (by positivity)
  calc
    _ ≤ ∑ k ∈ Finset.range (M + H), w k := by
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (by omega)) (fun k _ _ => hw k)
    _ = (∑ k ∈ Finset.range M, w k) + ∑ k ∈ Finset.range H, w (M + k) := Finset.sum_range_add ..
    _ ≤ _ := by change _ ≤ (2 + 2 * (D : ℝ)) * q * a; linarith [add_le_add hHead hTail]

/-- Step 7. Linear shells partition the contributing pairs. Thin-shell packing
bounds each fiber, and the band and two-point bounds control its weight. -/
theorem overlap_of_linear_shells {d : ℕ} {T B : Type*} [DecidableEq T] [LinearOrder B]
    (R : Finset B) (I : B → Finset T) (x : B → Space (d + 2)) (hd : 1 ≤ d)
    {δ q ρ : ℝ} (hδ : 0 < δ) (hq : 0 < q) (hρ : 0 < ρ) (hρpow : ρ ^ (d + 1) = q⁻¹)
    (c D : ℝ≥0) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hGlobal : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → δ ≤ dist (x i) (x j))
    (hShell : LinearShellSeparation R I x δ c)
    (hBand : ∀ i ∈ R, ((I i).card : ℝ) ≤ 2 * q)
    (hLower : ∀ i ∈ R, q ≤ ((I i).card : ℝ))
    (hPair : ∀ i ∈ R, ∀ j ∈ R, 0 < dist (x i) (x j) →
      ((I i ∩ I j).card : ℝ) ≤ (D : ℝ) / dist (x i) (x j) ^ (d + 1)) :
    GlobalOrderedOverlapBound (linearShellOverlapConstant d c D * Real.toNNReal (ρ / δ) : ℝ≥0)
      R I := by
  classical
  let C := (thinShellPackingConstant (d + 1) c : ℝ)
  unfold GlobalOrderedOverlapBound
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  let weight (j : B) := ((I i ∩ I j).card : ℝ)
  let J := R.filter fun j => i < j ∧ (I i ∩ I j).Nonempty
  let distanceIndex (j : B) := ⌊dist (x i) (x j) / δ⌋₊
  let index (j : B) := distanceIndex j - 1
  let H := ∑ j ∈ R, distanceIndex j
  have hPositive (j : B) (hj : j ∈ J) : 1 ≤ distanceIndex j := by
    obtain ⟨hjR, hij, _⟩ := Finset.mem_filter.mp hj
    apply Nat.le_floor
    simpa using (le_div_iff₀ hδ).2 (by simpa using hGlobal i hi j hjR hij.ne)
  have hMaps : (J : Set B).MapsTo index (Finset.range H) := by
    intro j hj
    have hjR := (Finset.mem_filter.mp (show j ∈ J from hj)).1
    have hBound : distanceIndex j ≤ H := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hjR
    apply Finset.mem_range.mpr
    change distanceIndex j - 1 < H
    have := hPositive j hj
    omega
  have hFiber (k : ℕ) :
      (J.filter fun j => index j = k) = linearShellNeighbors R I x δ i (k + 1) := by
    ext j
    constructor
    · intro hj
      obtain ⟨hjJ, hk⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjR, hij, hI⟩ := Finset.mem_filter.mp hjJ
      have hk' : distanceIndex j = k + 1 := by
        have := hPositive j hjJ
        change distanceIndex j - 1 = k at hk
        omega
      have hLo := Nat.floor_le (div_nonneg (dist_nonneg : 0 ≤ dist (x i) (x j)) hδ.le)
      have hHi := Nat.lt_floor_add_one (dist (x i) (x j) / δ)
      change (distanceIndex j : ℝ) ≤ _ at hLo
      change _ < (distanceIndex j : ℝ) + 1 at hHi
      rw [hk'] at hLo hHi
      exact Finset.mem_filter.mpr ⟨hjR, hij, hI, (le_div_iff₀ hδ).1 hLo,
        (div_lt_iff₀ hδ).1 hHi⟩
    · intro hj
      obtain ⟨hjR, hij, hI, hLo, hHi⟩ := Finset.mem_filter.mp hj
      have hKLo : k + 1 ≤ distanceIndex j := Nat.le_floor ((le_div_iff₀ hδ).2 hLo)
      have hKHi : distanceIndex j < k + 1 + 1 := (Nat.floor_lt
        (div_nonneg (dist_nonneg : 0 ≤ dist (x i) (x j)) hδ.le)).2 (by
          simpa only [Nat.cast_add, Nat.cast_one] using (div_lt_iff₀ hδ).2 hHi)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hjR, hij, hI⟩, ?_⟩
      change distanceIndex j - 1 = k
      omega
  have hAll : (∑ j ∈ R.filter (fun j => i < j), weight j) = ∑ j ∈ J, weight j := by
    symm
    apply Finset.sum_subset (fun j hj => ?_) (fun j hj hJ => ?_)
    · obtain ⟨hjR, hij, _⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjR, hij⟩
    · obtain ⟨hjR, hij⟩ := Finset.mem_filter.mp hj
      have hempty : ¬ (I i ∩ I j).Nonempty := fun hI => hJ (Finset.mem_filter.mpr ⟨hjR, hij, hI⟩)
      simp [weight, Finset.not_nonempty_iff_eq_empty.mp hempty]
  rw [show (∑ j ∈ R.filter (fun j => i < j), ((I i ∩ I j).card : ℝ)) = _ from hAll,
    ← Finset.sum_fiberwise_of_maps_to hMaps weight]
  let w (k : ℕ) := min (2 * q) ((D : ℝ) / (((k : ℝ) + 1) * δ) ^ (d + 1))
  calc
    _ ≤ ∑ k ∈ Finset.range H, C * w k := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hFiber k]
      let S := linearShellNeighbors R I x δ i (k + 1)
      let r := ((k : ℝ) + 1) * δ
      have hr : 0 < r := by unfold r; positivity
      have hδr : δ ≤ r := by unfold r; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hCount : (S.card : ℝ) ≤ C := by
        apply euclidean_thin_shell_card_le S x (x i) hc hc₁ hr hδr
        · intro j hj
          rw [dist_comm]
          simpa only [r, Nat.cast_add, Nat.cast_one] using
            (Finset.mem_filter.mp (show j ∈ S from hj)).2.2.2.1
        · intro j hj
          rw [dist_comm]
          have hHi := (Finset.mem_filter.mp (show j ∈ S from hj)).2.2.2.2
          rw [show r + δ = (((k + 1 : ℕ) : ℝ) + 1) * δ by simp [r]; ring]
          exact hHi.le
        · simpa only [S, r, Nat.cast_add, Nat.cast_one] using hShell i hi (k + 1) (by omega)
      have hw : 0 ≤ w k := le_min (by positivity) (by positivity)
      calc
        _ ≤ ∑ _j ∈ S, w k := by
          refine Finset.sum_le_sum fun j hj => le_min ?_ ?_
          · exact (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans
              (hBand i hi)
          · obtain ⟨hjR, _, _, hLo, _⟩ := Finset.mem_filter.mp hj
            have hjLo : r ≤ dist (x i) (x j) := by
              simpa only [r, Nat.cast_add, Nat.cast_one] using hLo
            exact (hPair i hi j hjR (hr.trans_le hjLo)).trans
              (div_le_div_of_nonneg_left D.coe_nonneg (pow_pos hr _)
                (pow_le_pow_left₀ hr.le hjLo _))
        _ = (S.card : ℝ) * w k := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hCount hw
    _ ≤ C * ((2 + 2 * (D : ℝ)) * q * (ρ / δ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (linear_shell_weights_le d H hd hδ hq hρ hρpow D)
        (thinShellPackingConstant (d + 1) c).coe_nonneg
    _ = (C * (2 + 2 * (D : ℝ)) * (ρ / δ)) * q := by ring
    _ ≤ _ := by
      simpa only [linearShellOverlapConstant, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat,
        Real.coe_toNNReal _ (div_nonneg hρ.le hδ.le), C] using
        mul_le_mul_of_nonneg_left (hLower i hi)
          (show 0 ≤ C * (2 + 2 * (D : ℝ)) * (ρ / δ) by unfold C; positivity)

end Kakeya.Ninety182
