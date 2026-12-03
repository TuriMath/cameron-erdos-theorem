import Mathlib
import Theorems.CameronErdos.Lemmas.GranularFamily

/-!
# Cameron–Erdős, Lemma 4g: the real-analysis estimates for the container count (Euler)

Elementary estimates: a linear function is eventually below `2^{cN}`, and
`#{E ⊆ Z/pZ : |E| ≤ εp} ≤ 2^{γN/4}` for `ε ≤ (γ/100)²` and `p ≤ 4N`.
-/

namespace TuriMath.CameronErdos.Lemmas

lemma two_rpow_eq_exp (y : ℝ) : (2 : ℝ) ^ y = Real.exp (Real.log 2 * y) :=
  Real.rpow_def_of_pos (by norm_num) y

/-- A linear function is eventually below `2^{cN}`. -/
lemma exists_lin_le_two_pow {c : ℝ} (hc : 0 < c) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → (4 * (N : ℝ)) ≤ (2 : ℝ) ^ (c * N) := by
  have hl : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  refine ⟨⌈8 / (c * 0.6931471803) ^ 2⌉₊ + 1, fun N hN => ?_⟩
  have hN' : 8 / (c * 0.6931471803) ^ 2 ≤ N := by
    have := Nat.le_ceil (8 / (c * 0.6931471803) ^ 2)
    have : ((⌈8 / (c * 0.6931471803) ^ 2⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : _ ≤ N)
    linarith [Nat.le_ceil (8 / (c * 0.6931471803) ^ 2)]
  rw [two_rpow_eq_exp]
  set y := Real.log 2 * (c * N) with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hy0
  have hNpos : (0 : ℝ) < N := by
    have : (0 : ℝ) < 8 / (c * 0.6931471803) ^ 2 := by positivity
    linarith
  have hy2 : 4 * (N : ℝ) ≤ y ^ 2 / 2 := by
    have hcl : c * 0.6931471803 ≤ Real.log 2 * c := by nlinarith
    have h2 : (c * 0.6931471803 * N) ^ 2 ≤ y ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [hy]; nlinarith
    have h3 : 8 ≤ (c * 0.6931471803) ^ 2 * N := by
      rw [div_le_iff₀ (by positivity)] at hN'
      linarith
    have : 8 * N ≤ (c * 0.6931471803 * N) ^ 2 := by nlinarith
    linarith
  linarith

lemma log_inv_le {ε : ℝ} (hε : 0 < ε) : Real.log (1 / ε) ≤ 2 / Real.sqrt ε := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have h1 : Real.log (1 / ε) = 2 * Real.log (1 / Real.sqrt ε) := by
    rw [← Real.log_rpow (by positivity)]
    congr 1
    rw [Real.rpow_two, div_pow, Real.sq_sqrt hε.le]; simp
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / Real.sqrt ε by positivity)
  rw [h1]
  have : 1 / Real.sqrt ε - 1 ≤ 1 / Real.sqrt ε := by linarith
  have := h2.trans this
  calc 2 * Real.log (1 / Real.sqrt ε) ≤ 2 * (1 / Real.sqrt ε) := by linarith
    _ = 2 / Real.sqrt ε := by ring

/-- `#{E : |E| ≤ εp} ≤ 2^{γN/4}` when `ε ≤ (γ/100)²`, `p ≤ 4N`. -/
lemma egen_le_two_pow {N p : ℕ} [NeZero p] {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεγ : ε ≤ (γ / 100) ^ 2) (hp : p ≤ 4 * N) :
    ((egen p ⌊ε * p⌋₊).card : ℝ) ≤ (2 : ℝ) ^ (γ / 4 * N) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hpr : (p : ℝ) ≤ 4 * N := by exact_mod_cast hp
  have h1 := egen_card_le (p := p) ⌊ε * p⌋₊ hε hε1
  refine h1.trans ?_
  have hm : (⌊ε * p⌋₊ : ℝ) ≤ ε * p := Nat.floor_le (by positivity)
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hlog0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hsqrt : Real.sqrt ε ≤ γ / 100 := by
    rw [Real.sqrt_le_left (by positivity)]; exact hεγ
  have hεs : ε ≤ Real.sqrt ε := by
    calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε.le).symm
      _ ≤ 1 * Real.sqrt ε := by
          apply mul_le_mul_of_nonneg_right _ hs.le
          rw [Real.sqrt_le_one]; exact hε1
      _ = _ := one_mul _
  have e1 : (1 + ε) ^ p ≤ Real.exp (ε * p) := by
    calc (1 + ε) ^ p ≤ (Real.exp ε) ^ p :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ε]) p
      _ = Real.exp (ε * p) := by rw [← Real.exp_nat_mul, mul_comm]
  have e2 : 1 / ε ^ ⌊ε * p⌋₊ ≤ Real.exp (ε * p * Real.log (1 / ε)) := by
    have : 1 / ε ^ ⌊ε * p⌋₊ = Real.exp (⌊ε * p⌋₊ * Real.log (1 / ε)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity), one_div_pow]
    rw [this]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hm hlog0)
  have e3 : ε * p + ε * p * Real.log (1 / ε) ≤ 3 * p * Real.sqrt ε := by
    have h1 : ε * p * Real.log (1 / ε) ≤ ε * p * (2 / Real.sqrt ε) :=
      mul_le_mul_of_nonneg_left (log_inv_le hε) (by positivity)
    have h2 : ε * p * (2 / Real.sqrt ε) = 2 * p * Real.sqrt ε := by
      field_simp
      rw [Real.sq_sqrt hε.le]
    have h3 : ε * p ≤ p * Real.sqrt ε := by nlinarith
    nlinarith
  have e4 : 3 * p * Real.sqrt ε ≤ Real.log 2 * (γ / 4 * N) := by
    have hl : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
    have : 3 * (p : ℝ) * Real.sqrt ε ≤ 3 * (4 * N) * (γ / 100) := by
      apply mul_le_mul (by nlinarith) hsqrt hs.le (by positivity)
    have hN : (0 : ℝ) ≤ N := by positivity
    nlinarith [mul_nonneg hγ.le hN]
  calc (1 + ε) ^ p / ε ^ ⌊ε * p⌋₊ = (1 + ε) ^ p * (1 / ε ^ ⌊ε * p⌋₊) := by ring
    _ ≤ Real.exp (ε * p) * Real.exp (ε * p * Real.log (1 / ε)) :=
        mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = Real.exp (ε * p + ε * p * Real.log (1 / ε)) := by rw [Real.exp_add]
    _ ≤ Real.exp (Real.log 2 * (γ / 4 * N)) := Real.exp_le_exp.2 (e3.trans e4)
    _ = (2 : ℝ) ^ (γ / 4 * N) := (two_rpow_eq_exp _).symm

end TuriMath.CameronErdos.Lemmas
