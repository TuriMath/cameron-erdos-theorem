import Mathlib
import Theorems.CameronErdos.Lemmas.FourierCounting
import Theorems.CameronErdos.Lemmas.Reduction

/-!
# Cameron–Erdős, Lemma 3: the large spectrum (Euler)

Green, "The Cameron–Erdős conjecture" (arXiv:math/0304058), §3, works on `G = Z/pZ`
with the spectrum `R = {r ≠ 0 : |Â(r)| ≥ δp}` of `A`.  This file proves everything in §3 that is
about the spectrum itself (we use the unnormalised `ZMod.dft`, so Green's `δp` is a threshold `θ`):

* `norm_dft_ind_le`: `|Â(r)| ≤ |A|`.
* `card_spectrum_mul_sq_le` (Green (12) and `k < α/δ²`): `|R| θ² ≤ N |A|` (Parseval).
* `exists_large_coeff` (the large-spectrum lemma): a non-empty sum-free `A ⊆ Z/NZ` has a
  non-trivial `r` with `|Â(r)| ≥ |A|²/N` (from Lemma 2); in particular density `≈ 1/2` gives a
  coefficient `≳ N/4`.
* `exists_simul_approx` (the pigeonhole in Green's Prop. 5, "standard application of the pigeonhole
  principle"): if `∏_{r∈R} m_r < N` there is `d ≠ 0` with `‖d r / N‖ < 1/m_r` for all `r ∈ R`.
* `exists_good_length` (Green's Prop. 5): the existence of a *good length* `d`, in the form
  `‖d r/N‖ < (1/(4L)) (θ/|Â(r)|)^{1/2}` for every `r` in the spectrum, whenever
  `(8 L √(|A|/θ))^{⌊N|A|/θ²⌋} < N`.

**Two-part form (issue #7, Euler's correction on #3).** Nothing in this file loses any factor:
Lemma 1 is an exact injection `count N ≤ #sum-free ⊆ Z/pZ`, and the statements here are for each
individual set `A`.  Granularization and the container count (items 4, 5) consume `exists_good_length`
for the sets `A`; only the family `F` of containers is allowed to lose (a `2^{o(N)}` factor), and
that is compared against the slack `2^{(1/2 - c)N}` of the sets with `|A'| ≤ (1/2 - 1/120)N`,
while the near-extremal sets are counted directly in `[N]` (Green, Cor. 13).
-/

namespace TuriMath.CameronErdos.Lemmas

open Finset ZMod

variable {N : ℕ} [NeZero N]

lemma norm_dft_ind_le (A : Finset (ZMod N)) (k : ZMod N) : ‖𝓕 (ind A) k‖ ≤ A.card := by
  classical
  rw [dft_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j : ZMod N, ‖stdAddChar (-(j * k)) • ind A j‖ = if j ∈ A then (1 : ℝ) else 0 := by
    intro j
    by_cases h : j ∈ A <;> simp [ind, h, AddChar.norm_apply]
  simp only [this]
  simp

/-- The spectrum `{k ≠ 0 : θ ≤ |Â(k)|}`. -/
noncomputable def spectrum (A : Finset (ZMod N)) (θ : ℝ) : Finset (ZMod N) := by
  classical exact univ.filter fun k => k ≠ 0 ∧ θ ≤ ‖𝓕 (ind A) k‖

lemma mem_spectrum {A : Finset (ZMod N)} {θ : ℝ} {k : ZMod N} :
    k ∈ spectrum A θ ↔ k ≠ 0 ∧ θ ≤ ‖𝓕 (ind A) k‖ := by
  classical simp [spectrum]

/-- **Size of the spectrum** (Parseval): `|R| θ² ≤ N |A|`. -/
theorem card_spectrum_mul_sq_le (A : Finset (ZMod N)) {θ : ℝ} (hθ : 0 ≤ θ) :
    ((spectrum A θ).card : ℝ) * θ ^ 2 ≤ N * A.card := by
  calc ((spectrum A θ).card : ℝ) * θ ^ 2 = ∑ _k ∈ spectrum A θ, θ ^ 2 := by simp
    _ ≤ ∑ k ∈ spectrum A θ, ‖𝓕 (ind A) k‖ ^ 2 :=
        Finset.sum_le_sum fun k hk => pow_le_pow_left₀ hθ (mem_spectrum.1 hk).2 2
    _ ≤ ∑ k, ‖𝓕 (ind A) k‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ = N * A.card := by rw [parseval, sum_norm_sq_ind]

/-- **Large-spectrum lemma** (Green §3, via Lemma 2): a non-empty sum-free `A ⊆ Z/NZ` has a
non-trivial frequency `k` with `|A|²/N ≤ |Â(k)|`. -/
theorem exists_large_coeff (A : Finset (ZMod N)) (hne : A.Nonempty) (hA : solCount A A A = 0) :
    ∃ k : ZMod N, k ≠ 0 ∧ (A.card : ℝ) ^ 2 / N ≤ ‖𝓕 (ind A) k‖ := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hc : (0 : ℝ) < (A.card : ℝ) ^ 2 / N := by
    have : (0 : ℝ) < A.card := by exact_mod_cast hne.card_pos
    positivity
  set c : NNReal := ⟨(A.card : ℝ) ^ 2 / N, hc.le⟩ with hcdef
  have hcoe : (c : ℝ) = (A.card : ℝ) ^ 2 / N := rfl
  have hlt : (univ.erase (0 : ZMod N)).sup (fun k => ‖𝓕 (ind A) k‖₊) < c := by
    refine (Finset.sup_lt_iff (by rw [← NNReal.coe_lt_coe, hcoe]; simpa using hc)).2 fun k hk => ?_
    have := hcon k (Finset.ne_of_mem_erase hk)
    rw [← NNReal.coe_lt_coe, hcoe]; simpa using this
  set M := (univ.erase (0 : ZMod N)).sup (fun k => ‖𝓕 (ind A) k‖₊) with hM
  have hbound := card_sq_le_of_no_solutions A (M := (M : ℝ)) M.2 (fun k hk => by
    have := Finset.le_sup (f := fun k => ‖𝓕 (ind A) k‖₊) (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
    exact_mod_cast this) hA
  have hMc : (M : ℝ) < (A.card : ℝ) ^ 2 / N := by
    rw [← hcoe]; exact_mod_cast hlt
  rw [lt_div_iff₀ hN] at hMc
  linarith


/-! ### Simultaneous approximation (pigeonhole) -/

/-- `‖x / N‖`: the distance from `x / N` to the nearest integer, for `x : ZMod N`. -/
noncomputable def circDist (x : ZMod N) : ℝ := ((min x.val (N - x.val) : ℕ) : ℝ) / N

lemma min_val_sub_le (a b : ZMod N) (D : ℕ) (h1 : a.val ≤ b.val + D) (h2 : b.val ≤ a.val + D) :
    min (a - b).val (N - (a - b).val) ≤ D := by
  rcases le_total b.val a.val with h | h
  · rw [ZMod.val_sub h]
    exact (min_le_left _ _).trans (by omega)
  · by_cases hab : a = b
    · subst hab; simp
    · have hne : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
      have h3 : (b - a).val = b.val - a.val := ZMod.val_sub h
      have h4 : (a - b).val = N - (b - a).val := by
        have : NeZero (b - a) := ⟨hne⟩
        rw [show a - b = -(b - a) by ring, ZMod.val_neg_of_ne_zero]
      have h5 : (b - a).val < N := ZMod.val_lt _
      refine (min_le_right _ _).trans ?_
      omega

/-- **Simultaneous Dirichlet approximation** (pigeonhole step of Green's Prop. 5): if
`∏_{r ∈ R} m_r < N` there is `d ≠ 0` with `‖d r / N‖ < 1 / m_r` for all `r ∈ R`. -/
theorem exists_simul_approx (R : Finset (ZMod N)) (m : ZMod N → ℕ) (hm : ∀ r ∈ R, 0 < m r)
    (h : ∏ r ∈ R, m r < N) :
    ∃ d : ZMod N, d ≠ 0 ∧ ∀ r ∈ R, circDist (d * r) < 1 / (m r : ℝ) := by
  classical
  let f : ZMod N → (∀ r ∈ R, ℕ) := fun d r _ => (d * r).val * m r / N
  have hcard : (R.pi fun r => Finset.range (m r)).card < (Finset.univ : Finset (ZMod N)).card := by
    rw [Finset.card_pi, Finset.card_univ, ZMod.card]
    simpa using h
  have hmaps : ∀ d ∈ (Finset.univ : Finset (ZMod N)), f d ∈ R.pi fun r => Finset.range (m r) := by
    intro d _
    rw [Finset.mem_pi]
    intro r hr
    rw [Finset.mem_range]
    show (d * r).val * m r / N < m r
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne N))]
    have := ZMod.val_lt (d * r)
    have := hm r hr
    nlinarith
  obtain ⟨d1, -, d2, -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  refine ⟨d1 - d2, sub_ne_zero.2 hne, fun r hr => ?_⟩
  have hq : (d1 * r).val * m r / N = (d2 * r).val * m r / N := congrFun (congrFun heq r) hr
  have hmr := hm r hr
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have e1 := Nat.div_add_mod ((d1 * r).val * m r) N
  have e2 := Nat.div_add_mod ((d2 * r).val * m r) N
  have m1 := Nat.mod_lt ((d1 * r).val * m r) hN
  have m2 := Nat.mod_lt ((d2 * r).val * m r) hN
  rw [hq] at e1
  -- the two values `x1 = (d1 r).val`, `x2 = (d2 r).val` satisfy `|x1 - x2| m < N`
  set x1 := (d1 * r).val
  set x2 := (d2 * r).val
  have key : ∃ D : ℕ, D * m r < N ∧ x1 ≤ x2 + D ∧ x2 ≤ x1 + D := by
    rcases le_total x1 x2 with hh | hh
    · refine ⟨x2 - x1, ?_, by omega, by omega⟩
      rw [tsub_mul]; omega
    · refine ⟨x1 - x2, ?_, by omega, by omega⟩
      rw [tsub_mul]; omega
  obtain ⟨D, hD, h1, h2⟩ := key
  have hmin := min_val_sub_le (d1 * r) (d2 * r) D h1 h2
  unfold circDist
  rw [show (d1 - d2) * r = d1 * r - d2 * r by ring]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmr' : (0 : ℝ) < m r := by exact_mod_cast hmr
  rw [div_lt_div_iff₀ hNr hmr']
  have : ((min (d1 * r - d2 * r).val (N - (d1 * r - d2 * r).val) : ℕ) : ℝ) ≤ D := by
    exact_mod_cast hmin
  have hDr : (D : ℝ) * m r < N := by exact_mod_cast hD
  nlinarith


/-- **Good lengths exist** (Green's Prop. 5, unnormalised).  Let `θ > 0` be the spectrum threshold
(Green's `δp`) and `L ≥ 1`.  If `(8 L √(|A|/θ))^{⌊N|A|/θ²⌋} < N` (and `N > 1`) then there is
`d ≠ 0` with `‖d r / N‖ ≤ (1/(4L)) (θ / |Â(r)|)^{1/2}` for every `r` in the spectrum of `A`,
Green's condition (4).  (Green gets the exponent bound via AM–GM; the cruder `|Â(r)| ≤ |A|` used
here only changes the constant inside the base, which is harmless for §4's parameters.) -/
theorem exists_good_length (A : Finset (ZMod N)) {θ : ℝ} (hθ : 0 < θ) (L : ℕ) (hL : 1 ≤ L)
    (hN1 : 1 < N)
    (hp : (8 * (L : ℝ) * Real.sqrt (A.card / θ)) ^ ⌊(N : ℝ) * A.card / θ ^ 2⌋₊ < N) :
    ∃ d : ZMod N, d ≠ 0 ∧ ∀ r ∈ spectrum A θ,
      circDist (d * r) ≤ 1 / (4 * (L : ℝ)) * Real.sqrt (θ / ‖𝓕 (ind A) r‖) := by
  set R := spectrum A θ with hR
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  let x : ZMod N → ℝ := fun r => ‖𝓕 (ind A) r‖ / θ
  have hx1 : ∀ r ∈ R, 1 ≤ x r := fun r hr => by
    have := (mem_spectrum.1 hr).2
    show 1 ≤ ‖𝓕 (ind A) r‖ / θ
    rw [le_div_iff₀ hθ]; linarith
  let m : ZMod N → ℕ := fun r => ⌈4 * (L : ℝ) * Real.sqrt (x r)⌉₊
  have hsq : ∀ r ∈ R, 1 ≤ Real.sqrt (x r) := fun r hr => by
    rw [Real.one_le_sqrt]; exact hx1 r hr
  have hmge : ∀ r ∈ R, 4 * (L : ℝ) * Real.sqrt (x r) ≤ m r := fun r _ => Nat.le_ceil _
  have hm0 : ∀ r ∈ R, 0 < m r := fun r hr => by
    have := hmge r hr
    have h4 : (4 : ℝ) ≤ 4 * (L : ℝ) * Real.sqrt (x r) := by nlinarith [hsq r hr]
    have : (0 : ℝ) < m r := by linarith
    exact_mod_cast this
  set b : ℝ := 8 * (L : ℝ) * Real.sqrt (A.card / θ) with hb
  have hmle : ∀ r ∈ R, (m r : ℝ) ≤ b := fun r hr => by
    have h1 : (m r : ℝ) < 4 * (L : ℝ) * Real.sqrt (x r) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : Real.sqrt (x r) ≤ Real.sqrt (A.card / θ) := by
      apply Real.sqrt_le_sqrt
      show ‖𝓕 (ind A) r‖ / θ ≤ A.card / θ
      exact div_le_div_of_nonneg_right (norm_dft_ind_le A r) hθ.le
    have h3 := hsq r hr
    nlinarith
  have hprod : ∏ r ∈ R, m r < N := by
    by_cases hRe : R = ∅
    · rw [hRe]; simpa using hN1
    · obtain ⟨r0, hr0⟩ := Finset.nonempty_iff_ne_empty.2 hRe
      have hb1 : 1 ≤ b := by
        have := hmle r0 hr0
        have : (1 : ℝ) ≤ m r0 := by exact_mod_cast hm0 r0 hr0
        linarith
      have hk : R.card ≤ ⌊(N : ℝ) * A.card / θ ^ 2⌋₊ := by
        apply Nat.le_floor
        rw [le_div_iff₀ (by positivity)]
        exact card_spectrum_mul_sq_le A hθ.le
      have : ((∏ r ∈ R, m r : ℕ) : ℝ) ≤ b ^ R.card := by
        push_cast
        calc ∏ r ∈ R, (m r : ℝ) ≤ ∏ r ∈ R, b :=
              by
              gcongr with r hr
              exact hmle r hr
          _ = b ^ R.card := by simp
      have h2 : b ^ R.card ≤ b ^ ⌊(N : ℝ) * A.card / θ ^ 2⌋₊ := pow_le_pow_right₀ hb1 hk
      have : ((∏ r ∈ R, m r : ℕ) : ℝ) < N := by linarith
      exact_mod_cast this
  obtain ⟨d, hd, hdr⟩ := exists_simul_approx R m hm0 hprod
  refine ⟨d, hd, fun r hr => ?_⟩
  have h1 := hdr r hr
  have hmpos : (0 : ℝ) < m r := by exact_mod_cast hm0 r hr
  have hs := hsq r hr
  have hsx : Real.sqrt (θ / ‖𝓕 (ind A) r‖) = 1 / Real.sqrt (x r) := by
    show _ = 1 / Real.sqrt (‖𝓕 (ind A) r‖ / θ)
    rw [one_div, ← Real.sqrt_inv, inv_div]
  rw [hsx]
  refine h1.le.trans ?_
  have := hmge r hr
  rw [div_mul_div_comm, one_mul, div_le_div_iff₀ hmpos (by positivity)]
  nlinarith

end TuriMath.CameronErdos.Lemmas
