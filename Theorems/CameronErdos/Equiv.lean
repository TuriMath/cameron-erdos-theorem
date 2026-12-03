import Mathlib
import Theorems.CameronErdos.A
import Theorems.CameronErdos.B

namespace TuriMath.CameronErdos

open Filter Asymptotics Pointwise

lemma sumFree_iff (S : Finset ℕ) : A.SumFree S ↔ B.SumFree S := by
  unfold A.SumFree B.SumFree
  rw [Finset.disjoint_left]
  constructor
  · intro h a ha b hb hab
    exact h (Finset.add_mem_add ha hb) hab
  · intro h x hx hxS
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    exact h a ha b hb hxS

lemma count_eq (N : ℕ) : A.count N = B.count N := by
  unfold A.count B.count B.sumFreeSets
  congr 1
  ext S
  simp only [Finset.mem_filter]
  exact and_congr_right (fun _ => sumFree_iff S)

lemma two_rpow_sq (N : ℕ) : ((2 : ℝ) ^ ((N : ℝ) / 2)) ^ 2 = 2 ^ N := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  simp

theorem equiv : A.Statement ↔ B.Statement := by
  unfold A.Statement B.Statement
  simp only [count_eq]
  constructor
  · intro h
    obtain ⟨C, hC⟩ := h.bound
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC
    refine ⟨⌈C ^ 2⌉₊, N₀, fun N hN => ?_⟩
    have h1 := hN₀ N hN
    have hp : (0:ℝ) < (2:ℝ) ^ ((N : ℝ) / 2) := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hp.le] at h1
    have h2 : ((B.count N : ℝ)) ^ 2 ≤ (C * 2 ^ ((N : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, two_rpow_sq] at h2
    have h3 : (B.count N : ℝ) ^ 2 ≤ (⌈C ^ 2⌉₊ : ℝ) * 2 ^ N :=
      h2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    exact_mod_cast h3
  · rintro ⟨C, N₀, h⟩
    refine IsBigO.of_bound (Real.sqrt C) (eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩)
    have h1 := h N hN
    have hp : (0:ℝ) < (2:ℝ) ^ ((N : ℝ) / 2) := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hp.le]
    have h2 : (B.count N : ℝ) ^ 2 ≤ (Real.sqrt C * 2 ^ ((N : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, two_rpow_sq, Real.sq_sqrt (by positivity)]
      exact_mod_cast h1
    exact le_of_sq_le_sq h2 (by positivity) |>.trans_eq rfl

end TuriMath.CameronErdos
