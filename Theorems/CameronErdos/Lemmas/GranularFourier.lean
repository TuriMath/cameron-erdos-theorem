import Mathlib
import Theorems.CameronErdos.Lemmas.FourierCounting
import Theorems.CameronErdos.Lemmas.LargeSpectrum

/-!
# Cameron–Erdős, Lemma 4a: Fourier part of the granularization (Euler)

Green (arXiv:math/0304058) §3, Proposition 3.  For `A ⊆ Z/NZ` and a length `L`, let
`a₁(n) = |A ∩ (P + n)| / |P|` with `P = {-(L-1), …, L-1}` (the "smoothing" of `A`, for the good
length `d = 1`).  If every large-spectrum frequency `r` has `‖r/N‖ ≤ (1/(8L)) (θ/|Â(r)|)^{1/2}`,
then `|Â(r)| · |1 - ĝ(r)²| ≤ θ` for all `r`, and by Parseval `∑_n |A*A(n) - a₁*a₁(n)|² ≤ θ² |A|`.
Hence only few `n` have `A*A(n) = 0` and `a₁*a₁(n) ≥ τ`.
-/

namespace TuriMath.CameronErdos.Lemmas

open Finset ZMod Real

variable {N : ℕ} [NeZero N]

/-- Convolution of real functions. -/
def rconv (f g : ZMod N → ℝ) (n : ZMod N) : ℝ := ∑ y, f y * g (n - y)

/-- Convolution of complex functions. -/
def cconv (f g : ZMod N → ℂ) (n : ZMod N) : ℂ := ∑ y, f y * g (n - y)

lemma dft_cconv (f g : ZMod N → ℂ) (r : ZMod N) :
    𝓕 (cconv f g) r = 𝓕 f r * 𝓕 g r := by
  simp only [dft_apply, smul_eq_mul, cconv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun n => ?_
  simp only [Equiv.subRight_apply]
  have : -(n * r) = -(y * r) + -((n - y) * r) := by ring
  rw [this, AddChar.map_add_eq_mul]
  ring

/-- Smoothing of `A` over `{-(L-1), …, L-1}`. -/
noncomputable def sm (A : Finset (ZMod N)) (L : ℕ) (n : ZMod N) : ℝ := by
  classical exact (∑ j ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1),
    if n + (j : ZMod N) ∈ A then (1 : ℝ) else 0) / (2 * L - 1)

/-- The kernel `g(r) = (1/(2L-1)) ∑_{|j|<L} e(j r)`. -/
noncomputable def kern (L : ℕ) (r : ZMod N) : ℂ :=
  (∑ j ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1), stdAddChar ((j : ZMod N) * r)) / (2 * L - 1)

lemma dft_sm (A : Finset (ZMod N)) (L : ℕ) (r : ZMod N) :
    𝓕 (fun n => ((sm A L n : ℝ) : ℂ)) r = kern L r * 𝓕 (ind A) r := by
  classical
  simp only [dft_apply, smul_eq_mul, sm, kern]
  push_cast
  simp only [Finset.sum_div, Finset.sum_mul, Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight (j : ZMod N)) _ _ fun n => ?_
  simp only [Equiv.coe_addRight, ind]
  have : -(n * r) = ((j : ZMod N) * r) + -((n + (j : ZMod N)) * r) := by ring
  rw [this, AddChar.map_add_eq_mul]
  by_cases h : n + (j : ZMod N) ∈ A <;> simp [h] <;> ring


lemma sum_Icc_neg {M : Type*} [AddCommMonoid M] (f : ℤ → M) (L : ℕ) :
    ∑ j ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1), f (-j) =
      ∑ j ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1), f j := by
  refine Finset.sum_nbij' (fun j => -j) (fun j => -j) ?_ ?_ ?_ ?_ ?_ <;>
    intro j <;> simp [Finset.mem_Icc] <;> omega

/-- The real form of the kernel. -/
noncomputable def kerR (L : ℕ) (r : ZMod N) : ℝ :=
  (∑ j ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1), Real.cos (2 * π * j * r.val / N)) /
    (2 * L - 1)

lemma stdAddChar_int_mul (j : ℤ) (r : ZMod N) :
    stdAddChar ((j : ZMod N) * r) =
      Complex.exp (((2 * π * j * r.val / N : ℝ) : ℂ) * Complex.I) := by
  have : (j : ZMod N) * r = ((j * (r.val : ℤ) : ℤ) : ZMod N) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [this, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

lemma kern_eq (L : ℕ) (r : ZMod N) : kern L r = (kerR L r : ℂ) := by
  unfold kern kerR
  simp only [stdAddChar_int_mul]
  have hs : ∑ j ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1), Real.sin (2 * π * j * r.val / N) = 0 := by
    have := sum_Icc_neg (fun j : ℤ => Real.sin (2 * π * j * r.val / N)) L
    have h2 : ∑ j ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1), Real.sin (2 * π * ((-j : ℤ) : ℝ) * r.val / N)
        = - ∑ j ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1), Real.sin (2 * π * j * r.val / N) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.sin_neg]; congr 1; push_cast; ring
    linarith
  have : ∀ j : ℤ, Complex.exp (((2 * π * j * r.val / N : ℝ) : ℂ) * Complex.I) =
      (Real.cos (2 * π * j * r.val / N) : ℂ) + (Real.sin (2 * π * j * r.val / N) : ℂ) * Complex.I := by
    intro j
    rw [Complex.exp_mul_I]
    push_cast
    rfl
  simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hs]
  push_cast
  simp

lemma abs_kerR_le (L : ℕ) (hL : 1 ≤ L) (r : ZMod N) : |kerR L r| ≤ 1 := by
  unfold kerR
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < 2 * L - 1 := by linarith
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1), |Real.cos (2 * π * j * r.val / N)|
      ≤ ∑ j ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _
    _ = 2 * L - 1 := by
        simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
        have : ((L : ℤ) - 1 + 1 - -((L : ℤ) - 1)).toNat = 2 * L - 1 := by omega
        rw [this]
        push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * L)]
        ring


lemma one_sub_cos_le (j : ℤ) (r : ZMod N) :
    1 - Real.cos (2 * π * j * r.val / N) ≤ 2 * π ^ 2 * (j : ℝ) ^ 2 * circDist r ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hv : r.val < N := ZMod.val_lt r
  unfold circDist
  have key : ∀ x : ℝ, 1 - Real.cos x ≤ x ^ 2 / 2 := fun x => by
    have := Real.one_sub_sq_div_two_le_cos (x := x); linarith
  rcases le_total r.val (N - r.val) with h | h
  · rw [min_eq_left h]
    refine (key _).trans (le_of_eq ?_)
    field_simp
  · rw [min_eq_right h]
    have e : (2 * π * j * r.val / N : ℝ) = (j : ℝ) * (2 * π) - 2 * π * j * ((N - r.val : ℕ) : ℝ) / N := by
      rw [Nat.cast_sub hv.le]; field_simp; ring
    rw [e, Real.cos_int_mul_two_pi_sub]
    refine (key _).trans (le_of_eq ?_)
    field_simp

lemma sum_const_Icc (L : ℕ) (hL : 1 ≤ L) (c : ℝ) :
    ∑ _j ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1), c = c * (2 * L - 1) := by
  simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  have : ((L : ℤ) - 1 + 1 - -((L : ℤ) - 1)).toNat = 2 * L - 1 := by omega
  rw [this]
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * L)]
  ring

lemma sq_le_of_mem_Icc (L : ℕ) {j : ℤ} (hj : j ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1)) :
    (j : ℝ) ^ 2 ≤ ((L : ℝ) - 1) ^ 2 := by
  have h1 : -((L : ℝ) - 1) ≤ j := by
    have : ((-((L : ℤ) - 1) : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hj).1
    push_cast at this; linarith
  have h2 : (j : ℝ) ≤ (L : ℝ) - 1 := by
    have : (j : ℝ) ≤ (((L : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hj).2
    push_cast at this; linarith
  nlinarith

lemma one_sub_kerR_le (L : ℕ) (hL : 1 ≤ L) (r : ZMod N) :
    1 - kerR L r ≤ 2 * π ^ 2 * ((L : ℝ) - 1) ^ 2 * circDist r ^ 2 := by
  unfold kerR
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < 2 * L - 1 := by linarith
  rw [one_sub_div hpos.ne', div_le_iff₀ hpos]
  have : (2 * L - 1 : ℝ) - ∑ j ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1), Real.cos (2 * π * j * r.val / N)
      = ∑ j ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1), (1 - Real.cos (2 * π * j * r.val / N)) := by
    rw [Finset.sum_sub_distrib, sum_const_Icc L hL]; ring
  rw [this]
  calc _ ≤ ∑ _j ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1), 2 * π ^ 2 * ((L : ℝ) - 1) ^ 2 * circDist r ^ 2 := by
        refine Finset.sum_le_sum fun j hj => (one_sub_cos_le j r).trans ?_
        have h1 := sq_le_of_mem_Icc L hj
        have : (0 : ℝ) ≤ circDist r ^ 2 := by positivity
        gcongr
    _ = _ := sum_const_Icc L hL _


lemma circDist_zero : circDist (0 : ZMod N) = 0 := by simp [circDist]

/-- Green's inequality (6): `|Â(r)| |1 - g(r)²| ≤ θ`, from the good-length property. -/
lemma kernel_ok (A : Finset (ZMod N)) {θ : ℝ} (hθ : 0 < θ) (L : ℕ) (hL : 1 ≤ L)
    (hgood : ∀ r ∈ spectrum A θ,
      circDist r ≤ 1 / (8 * (L : ℝ)) * Real.sqrt (θ / ‖𝓕 (ind A) r‖)) (r : ZMod N) :
    ‖𝓕 (ind A) r‖ * |1 - kerR L r ^ 2| ≤ θ := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hg : |kerR L r| ≤ 1 := abs_kerR_le L hL r
  have hg1 := (abs_le.1 hg)
  have hb := one_sub_kerR_le L hL r
  have hsq : |1 - kerR L r ^ 2| ≤ 2 * (1 - kerR L r) := by
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  by_cases hr : r = 0
  · subst hr
    rw [circDist_zero] at hb
    have : kerR L (0 : ZMod N) = 1 := by nlinarith
    simp [this]; exact hθ.le
  by_cases hs : θ ≤ ‖𝓕 (ind A) r‖
  · have ha : 0 < ‖𝓕 (ind A) r‖ := hθ.trans_le hs
    have hc := hgood r (mem_spectrum.2 ⟨hr, hs⟩)
    have hc0 : 0 ≤ circDist r := by unfold circDist; positivity
    set a := ‖𝓕 (ind A) r‖
    have hc2 : circDist r ^ 2 ≤ θ / a / (64 * (L : ℝ) ^ 2) := by
      have h2 := pow_le_pow_left₀ hc0 hc 2
      refine h2.trans (le_of_eq ?_)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp; ring
    have hpi : π ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have hLL : ((L : ℝ) - 1) ^ 2 ≤ (L : ℝ) ^ 2 := by nlinarith
    have h3 : 2 * (1 - kerR L r) ≤ 4 * π ^ 2 * (L : ℝ) ^ 2 * (θ / a / (64 * (L : ℝ) ^ 2)) := by
      have : 2 * π ^ 2 * ((L : ℝ) - 1) ^ 2 * circDist r ^ 2 ≤
          2 * π ^ 2 * (L : ℝ) ^ 2 * (θ / a / (64 * (L : ℝ) ^ 2)) := by
        gcongr
      linarith
    have h4 : 4 * π ^ 2 * (L : ℝ) ^ 2 * (θ / a / (64 * (L : ℝ) ^ 2)) = π ^ 2 / 16 * θ / a := by
      field_simp; ring
    have h5 : |1 - kerR L r ^ 2| ≤ θ / a := by
      refine hsq.trans (h3.trans ?_)
      rw [h4]
      have : π ^ 2 / 16 * θ / a ≤ 1 * θ / a := by
        gcongr; linarith
      rw [one_mul] at this
      exact this
    calc a * |1 - kerR L r ^ 2| ≤ a * (θ / a) := mul_le_mul_of_nonneg_left h5 ha.le
      _ = θ := by field_simp
  · push_neg at hs
    have : |1 - kerR L r ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    calc _ ≤ ‖𝓕 (ind A) r‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ ≤ θ := by linarith


lemma cconv_ind_eq_zero (A : Finset (ZMod N)) (hA : solCount A A A = 0) {z : ZMod N} (hz : z ∈ A) :
    cconv (ind A) (ind A) z = 0 := by
  classical
  unfold cconv
  refine Finset.sum_eq_zero fun y _ => ?_
  by_contra hne
  have h1 : y ∈ A := by
    by_contra h; apply hne; simp [ind, h]
  have h2 : z - y ∈ A := by
    by_contra h; apply hne; simp [ind, h]
  have : (y, z - y) ∈ (A ×ˢ A).filter fun p => p.1 + p.2 ∈ A :=
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, h2⟩, by simpa using hz⟩
  have hc : ((A ×ˢ A).filter fun p => p.1 + p.2 ∈ A).card = 0 := hA
  rw [Finset.card_eq_zero] at hc
  rw [hc] at this
  simp at this

/-- **Parseval step of Green's Proposition 3.** For a sum-free `A` and `n ∈ A` the number of
`n ∈ A` with `a₁ * a₁ (n) ≥ τ` is at most `θ² |A| / τ²`. -/
theorem card_bad_mul_sq_le (A : Finset (ZMod N)) (hA : solCount A A A = 0) {θ : ℝ} (hθ : 0 < θ)
    (L : ℕ) (hL : 1 ≤ L)
    (hgood : ∀ r ∈ spectrum A θ,
      circDist r ≤ 1 / (8 * (L : ℝ)) * Real.sqrt (θ / ‖𝓕 (ind A) r‖))
    {τ : ℝ} (hτ : 0 < τ) :
    (((A.filter fun n => τ ≤ rconv (sm A L) (sm A L) n).card : ℕ) : ℝ) * τ ^ 2 ≤ θ ^ 2 * A.card := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set F : ZMod N → ℂ := fun n => cconv (ind A) (ind A) n - ((rconv (sm A L) (sm A L) n : ℝ) : ℂ)
    with hF
  have hFeq : F = cconv (ind A) (ind A) - cconv (fun n => ((sm A L n : ℝ) : ℂ))
      (fun n => ((sm A L n : ℝ) : ℂ)) := by
    funext n
    simp only [hF, Pi.sub_apply, cconv, rconv]
    push_cast; rfl
  have hFF : ∀ r, 𝓕 F r = 𝓕 (ind A) r ^ 2 * (1 - (kerR L r : ℂ) ^ 2) := by
    intro r
    rw [hFeq, map_sub, Pi.sub_apply, dft_cconv, dft_cconv, dft_sm, kern_eq]
    ring
  have hbound : ∀ r, ‖𝓕 F r‖ ^ 2 ≤ θ ^ 2 * ‖𝓕 (ind A) r‖ ^ 2 := by
    intro r
    have h1 : ‖𝓕 F r‖ = ‖𝓕 (ind A) r‖ * (‖𝓕 (ind A) r‖ * |1 - kerR L r ^ 2|) := by
      rw [hFF, norm_mul, norm_pow]
      have : ‖(1 - (kerR L r : ℂ) ^ 2)‖ = |1 - kerR L r ^ 2| := by
        rw [show (1 - (kerR L r : ℂ) ^ 2) = ((1 - kerR L r ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]
      rw [this]; ring
    rw [h1, mul_pow]
    have := kernel_ok A hθ L hL hgood r
    have h2 : (‖𝓕 (ind A) r‖ * |1 - kerR L r ^ 2|) ^ 2 ≤ θ ^ 2 :=
      pow_le_pow_left₀ (by positivity) this 2
    nlinarith [sq_nonneg ‖𝓕 (ind A) r‖]
  have hpars := parseval F
  have h3 : ∑ k, ‖𝓕 F k‖ ^ 2 ≤ θ ^ 2 * (N * A.card) := by
    calc ∑ k, ‖𝓕 F k‖ ^ 2 ≤ ∑ k, θ ^ 2 * ‖𝓕 (ind A) k‖ ^ 2 := Finset.sum_le_sum fun k _ => hbound k
      _ = θ ^ 2 * (N * A.card) := by rw [← Finset.mul_sum, parseval, sum_norm_sq_ind]
  have h4 : ((A.filter fun n => τ ≤ rconv (sm A L) (sm A L) n).card : ℝ) * τ ^ 2 ≤ ∑ j, ‖F j‖ ^ 2 := by
    calc _ = ∑ _n ∈ A.filter fun n => τ ≤ rconv (sm A L) (sm A L) n, τ ^ 2 := by simp
      _ ≤ ∑ n ∈ A.filter fun n => τ ≤ rconv (sm A L) (sm A L) n, ‖F n‖ ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hnA, hnτ⟩ := Finset.mem_filter.1 hn
          have : F n = -((rconv (sm A L) (sm A L) n : ℝ) : ℂ) := by
            simp [hF, cconv_ind_eq_zero A hA hnA]
          rw [this, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_pow_left₀ hτ.le (hnτ.trans (le_abs_self _)) 2
      _ ≤ ∑ j, ‖F j‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  rw [hpars] at h3
  have : (N : ℝ) * ∑ j, ‖F j‖ ^ 2 ≤ N * (θ ^ 2 * A.card) := by linarith
  have := le_of_mul_le_mul_left this hN
  linarith

end TuriMath.CameronErdos.Lemmas
