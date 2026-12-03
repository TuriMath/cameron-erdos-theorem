import Mathlib

/-!
# Cameron–Erdős, Lemma 2: Fourier counting on `ZMod N` (Euler)

Parseval, the convolution identity and the Fourier bound for the number of solutions of
`a + b = c` (`a ∈ A`, `b ∈ B`, `c ∈ C`), as used in Green, "Counting sets with small sumset and
the clique number of random Cayley graphs" (arXiv:math/0304058, §§2–3).

We use Mathlib's `ZMod.dft` (`𝓕 f k = ∑ j, stdAddChar (-(j * k)) • f j`, unnormalised) and
`ZMod.stdAddChar`; only the counting forms are new.
-/

namespace TuriMath.CameronErdos.Lemmas

open Finset ZMod

variable {N : ℕ} [NeZero N]

/-- Orthogonality: `∑_k e(k c) = N` if `c = 0` else `0`. -/
lemma sum_stdAddChar_mul (c : ZMod N) :
    ∑ k : ZMod N, stdAddChar (k * c) = if c = 0 then (N : ℂ) else 0 := by
  classical
  rw [AddChar.sum_mulShift c (isPrimitive_stdAddChar N)]
  simp [ZMod.card]

/-- Fourier inversion in pointwise form: `N * h x = ∑_k e(k x) 𝓕 h k`. -/
lemma dft_inversion (h : ZMod N → ℂ) (x : ZMod N) :
    (N : ℂ) * h x = ∑ k : ZMod N, stdAddChar (k * x) * 𝓕 h k := by
  have := congrFun (dft_dft h) (-x)
  simp only [dft_apply, smul_eq_mul, neg_neg] at this
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [dft_apply]

/-- `∑_a f a e(k a) = 𝓕 f (-k)`. -/
lemma sum_mul_stdAddChar (f : ZMod N → ℂ) (k : ZMod N) :
    ∑ a, f a * stdAddChar (k * a) = 𝓕 f (-k) := by
  simp only [dft_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]; congr 2; ring

/-- **Parseval** on `ZMod N`: `∑_k ‖𝓕 f k‖² = N ∑_j ‖f j‖²`. -/
theorem parseval (f : ZMod N → ℂ) :
    ∑ k, ‖𝓕 f k‖ ^ 2 = N * ∑ j, ‖f j‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  have key : ∀ k : ZMod N, 𝓕 f k * (starRingEnd ℂ) (𝓕 f k) =
      ∑ a, ∑ b, f b * (starRingEnd ℂ) (f a) * stdAddChar (k * (a - b)) := by
    intro k
    simp only [dft_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h1 : (starRingEnd ℂ) (stdAddChar (-(a * k))) = stdAddChar (a * k) := by
      rw [← AddChar.map_neg_eq_conj, neg_neg]
    rw [h1]
    have : k * (a - b) = a * k + -(b * k) := by ring
    rw [this, AddChar.map_add_eq_mul]
    ring
  have key2 : ∀ a b : ZMod N, ∑ k : ZMod N, f b * (starRingEnd ℂ) (f a) * stdAddChar (k * (a - b))
      = f b * (starRingEnd ℂ) (f a) * (if a - b = 0 then (N : ℂ) else 0) := by
    intro a b
    rw [← Finset.mul_sum, sum_stdAddChar_mul]
  simp_rw [key]
  rw [Finset.sum_comm]
  have : ∀ a : ZMod N, ∑ k : ZMod N, ∑ b, f b * (starRingEnd ℂ) (f a) * stdAddChar (k * (a - b))
      = (N : ℂ) * (f a * (starRingEnd ℂ) (f a)) := by
    intro a
    rw [Finset.sum_comm]
    simp_rw [key2]
    simp_rw [sub_eq_zero]
    simp [Finset.sum_ite_eq]
    ring
  simp_rw [this]
  rw [← Finset.mul_sum]

/-- **Convolution identity**: `N * ∑_{a,b} f a g b h (a+b) = ∑_k 𝓕f k 𝓕g k 𝓕h (-k)`. -/
theorem convolution (f g h : ZMod N → ℂ) :
    (N : ℂ) * ∑ a, ∑ b, f a * g b * h (a + b) =
      ∑ k, 𝓕 f k * 𝓕 g k * 𝓕 h (-k) := by
  have step : (N : ℂ) * ∑ a, ∑ b, f a * g b * h (a + b) =
      ∑ k, 𝓕 f (-k) * 𝓕 g (-k) * 𝓕 h k := by
    simp_rw [Finset.mul_sum]
    have : ∀ a b : ZMod N, (N : ℂ) * (f a * g b * h (a + b)) =
        ∑ k, (f a * stdAddChar (k * a)) * (g b * stdAddChar (k * b)) * 𝓕 h k := by
      intro a b
      have := dft_inversion h (a + b)
      calc (N : ℂ) * (f a * g b * h (a + b)) = f a * g b * ((N : ℂ) * h (a + b)) := by ring
        _ = _ := by
          rw [this, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_add, AddChar.map_add_eq_mul]; ring
    simp_rw [this]
    calc ∑ a, ∑ b, ∑ k, f a * stdAddChar (k * a) * (g b * stdAddChar (k * b)) * 𝓕 h k
        = ∑ k, ∑ a, ∑ b, f a * stdAddChar (k * a) * (g b * stdAddChar (k * b)) * 𝓕 h k := by
          rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
          exact Finset.sum_comm
      _ = ∑ k, 𝓕 f (-k) * 𝓕 g (-k) * 𝓕 h k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← sum_mul_stdAddChar f k, ← sum_mul_stdAddChar g k, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  rw [step]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun k => by simp)


/-! ### Counting solutions of `a + b = c` -/

/-- Indicator function of a finset of `ZMod N`, valued in `ℂ`. -/
noncomputable def ind (A : Finset (ZMod N)) : ZMod N → ℂ := by
  classical exact fun x => if x ∈ A then 1 else 0

/-- Number of solutions of `a + b = c` with `a ∈ A`, `b ∈ B`, `c ∈ C`
(counted as pairs `(a, b)`, `c = a + b` being determined). -/
def solCount (A B C : Finset (ZMod N)) : ℕ := by
  classical exact ((A ×ˢ B).filter fun p => p.1 + p.2 ∈ C).card

lemma sum_norm_sq_ind (A : Finset (ZMod N)) : ∑ j, ‖ind A j‖ ^ 2 = (A.card : ℝ) := by
  classical
  have : ∀ j, ‖ind A j‖ ^ 2 = if j ∈ A then (1 : ℝ) else 0 := by
    intro j; by_cases h : j ∈ A <;> simp [ind, h]
  simp [this]

lemma dft_ind_zero (A : Finset (ZMod N)) : 𝓕 (ind A) 0 = (A.card : ℂ) := by
  classical
  rw [dft_apply_zero]
  simp [ind]

/-- **Fourier formula for the number of solutions** of `a + b = c`:
`N · #{(a,b,c) ∈ A×B×C : a+b=c} = ∑_k Â(k) B̂(k) Ĉ(-k)` (unnormalised DFT). -/
theorem solCount_eq (A B C : Finset (ZMod N)) :
    (N : ℂ) * (solCount A B C : ℂ) =
      ∑ k, 𝓕 (ind A) k * 𝓕 (ind B) k * 𝓕 (ind C) (-k) := by
  classical
  rw [← convolution]
  congr 1
  have h1 : (A ×ˢ B).filter (fun p => p.1 + p.2 ∈ C) =
      (Finset.univ ×ˢ Finset.univ).filter
        (fun p : ZMod N × ZMod N => p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 ∈ C) := by
    ext p; simp [and_assoc]
  have h2 : solCount A B C = ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : ZMod N × ZMod N => p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 ∈ C)).card := by
    unfold solCount; rw [← h1]
  rw [h2, Finset.card_filter, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ B <;> by_cases hc : a + b ∈ C <;> simp [ind, ha, hb, hc]


/-- **Counting bound.** If every non-trivial Fourier coefficient of `1_A` has modulus at most `M`
(`0 ≤ M`), then the number of solutions of `a + b = c` differs from the expected
`|A||B||C| / N` by at most `M √(|B||C|)`. -/
theorem solCount_sub_main_le (A B C : Finset (ZMod N)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ k : ZMod N, k ≠ 0 → ‖𝓕 (ind A) k‖ ≤ M) :
    |(solCount A B C : ℝ) - (A.card : ℝ) * B.card * C.card / N| ≤
      M * Real.sqrt ((B.card : ℝ) * C.card) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h := solCount_eq A B C
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod N))] at h
  simp only [dft_ind_zero, neg_zero] at h
  have h2 : (N : ℂ) * (solCount A B C : ℂ) - (A.card : ℂ) * B.card * C.card =
      ∑ k ∈ Finset.univ.erase 0, 𝓕 (ind A) k * 𝓕 (ind B) k * 𝓕 (ind C) (-k) := by
    rw [h]; ring
  have h3 : ‖(N : ℂ) * (solCount A B C : ℂ) - (A.card : ℂ) * B.card * C.card‖ ≤
      M * ∑ k, ‖𝓕 (ind B) k‖ * ‖𝓕 (ind C) (-k)‖ := by
    rw [h2]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.univ.erase 0, ‖𝓕 (ind A) k * 𝓕 (ind B) k * 𝓕 (ind C) (-k)‖
        ≤ ∑ k ∈ Finset.univ.erase 0, M * (‖𝓕 (ind B) k‖ * ‖𝓕 (ind C) (-k)‖) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (hM k (Finset.ne_of_mem_erase hk))
            (by positivity)
      _ ≤ ∑ k, M * (‖𝓕 (ind B) k‖ * ‖𝓕 (ind C) (-k)‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun k _ _ => by positivity)
  have h4 : ∑ k, ‖𝓕 (ind B) k‖ * ‖𝓕 (ind C) (-k)‖ ≤ N * Real.sqrt ((B.card : ℝ) * C.card) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    have e1 := parseval (ind B)
    have e2 : ∑ k, ‖𝓕 (ind C) (-k)‖ ^ 2 = N * C.card := by
      rw [← sum_norm_sq_ind C, ← parseval (ind C)]
      exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun k => by simp)
    rw [e1, e2, sum_norm_sq_ind, ← Real.sqrt_mul (by positivity)]
    apply le_of_eq
    rw [show (N : ℝ) * B.card * (N * C.card) = (N : ℝ) ^ 2 * (B.card * C.card) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hN.le]
  have h5 : |(N : ℝ) * (solCount A B C : ℝ) - (A.card : ℝ) * B.card * C.card| ≤
      M * (N * Real.sqrt ((B.card : ℝ) * C.card)) := by
    have : ‖(N : ℂ) * (solCount A B C : ℂ) - (A.card : ℂ) * B.card * C.card‖ =
        |(N : ℝ) * (solCount A B C : ℝ) - (A.card : ℝ) * B.card * C.card| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
    rw [← this]
    exact h3.trans (mul_le_mul_of_nonneg_left h4 hM0)
  have : (solCount A B C : ℝ) - (A.card : ℝ) * B.card * C.card / N =
      ((N : ℝ) * (solCount A B C : ℝ) - (A.card : ℝ) * B.card * C.card) / N := by
    field_simp
  rw [this, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  linarith

/-- **Sum-free consequence** (Green §3): if `A` has no solution of `a + b = c` with all three in
`A`, and all non-trivial Fourier coefficients of `1_A` are at most `M` in modulus, then
`|A|² ≤ N M`. -/
theorem card_sq_le_of_no_solutions (A : Finset (ZMod N)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ k : ZMod N, k ≠ 0 → ‖𝓕 (ind A) k‖ ≤ M) (hA : solCount A A A = 0) :
    (A.card : ℝ) ^ 2 ≤ N * M := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h := solCount_sub_main_le A A A hM0 hM
  rw [hA] at h
  simp only [Nat.cast_zero, zero_sub, abs_neg] at h
  rw [Real.sqrt_mul_self (by positivity)] at h
  rcases Nat.eq_zero_or_pos A.card with h0 | h0
  · simp [h0]; positivity
  · have hpos : (0 : ℝ) < A.card := by exact_mod_cast h0
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hN] at h
    have : (A.card : ℝ) * (A.card ^ 2) ≤ (A.card : ℝ) * (M * N) := by nlinarith
    have := le_of_mul_le_mul_left this hpos
    linarith

end TuriMath.CameronErdos.Lemmas
