module

public import Kakeya.Ninety153Volume

@[expose] public section

namespace Kakeya.Ninety159

/-- When the tube count is large enough relative to the width, the axial
length is reached after logarithmically many doublings of that width. -/
theorem cylinderRadius_le_dyadic_mul_delta_of_large_count
    {d N extra : ℕ} {σ δ q : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hσ : 0 ≤ σ) (hq : 1 ≤ q)
    (hσ_le : σ ≤ (2 : ℝ) ^ extra) (hN : 2 ≤ N)
    (hLarge : ¬ ((N : ℝ) ^ 2 * δ ^ (d + 1) ≤ 1)) :
    Ninety153.cylinderRadius σ q (d + 1) ≤
      (2 : ℝ) ^ (extra + 2 * (Nat.log 2 N + 1)) * δ := by
  have hWidthPower : δ ^ (d + 1) ≤ δ := by
    simpa only [pow_one] using
      (pow_le_pow_of_le_one hδ.le hδ₁ (Nat.succ_le_succ (Nat.zero_le d)))
  have hCount : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hNReal : (0 : ℝ) ≤ N := by exact_mod_cast (show 0 ≤ N by omega)
  have hCountSq : (N : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * (Nat.log 2 N + 1)) := by
    rw [Nat.mul_comm 2, pow_mul]
    exact pow_le_pow_left₀ hNReal hCount.le _
  have hWidth : 1 ≤ (2 : ℝ) ^ (2 * (Nat.log 2 N + 1)) * δ :=
    (lt_of_not_ge hLarge).le.trans
      ((mul_le_mul_of_nonneg_left hWidthPower (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hCountSq hδ.le))
  calc
    Ninety153.cylinderRadius σ q (d + 1) ≤ σ :=
      div_le_self hσ (Real.one_le_rpow hq (by positivity))
    _ ≤ (2 : ℝ) ^ extra := hσ_le
    _ ≤ (2 : ℝ) ^ (extra + 2 * (Nat.log 2 N + 1)) * δ := by
      rw [pow_add, mul_assoc]
      exact le_mul_of_one_le_right (by positivity) hWidth

theorem dyadic_scale_count_le (extra N : ℕ) :
    extra + 2 * (Nat.log 2 N + 1) ≤ (extra + 2) * (Nat.log 2 N + 1) := by
  rw [Nat.add_mul]
  have hLog : 1 ≤ Nat.log 2 N + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hExtra := Nat.mul_le_mul_left extra hLog
  rw [Nat.mul_one] at hExtra
  exact Nat.add_le_add_right hExtra _

end Kakeya.Ninety159
