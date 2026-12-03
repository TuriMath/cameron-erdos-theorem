import Mathlib
import Theorems.CameronErdos.Lemmas.GranularSets

/-!
# Cameron–Erdős, Lemma 4d: dilation and good lengths in `Z/pZ` (Euler)

Green's "WLOG `d = 1`": dilating `A` by the inverse `v = d⁻¹` of a good length `d` turns `d` into `1`.
-/

namespace TuriMath.CameronErdos.Lemmas

open Finset ZMod

variable {p : ℕ} [NeZero p]

/-- Dilation of a finset of `Z/pZ` by `u`. -/
def dil (u : ZMod p) (A : Finset (ZMod p)) : Finset (ZMod p) := A.image (u * ·)

lemma vu_mul {u v : ZMod p} (h : v * u = 1) (x : ZMod p) : v * (u * x) = x := by
  rw [← mul_assoc, h, one_mul]

lemma uv_mul {u v : ZMod p} (h : v * u = 1) (x : ZMod p) : u * (v * x) = x := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

lemma mem_dil {u v : ZMod p} (h : v * u = 1) {A : Finset (ZMod p)} {x : ZMod p} :
    x ∈ dil u A ↔ v * x ∈ A := by
  classical
  unfold dil
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [vu_mul h]; exact ha
  · intro hx
    exact ⟨_, hx, uv_mul h x⟩

lemma solCount_dil {u v : ZMod p} (h : v * u = 1) (A B C : Finset (ZMod p)) :
    solCount (dil u A) (dil u B) (dil u C) = solCount A B C := by
  classical
  unfold solCount
  refine Finset.card_bij (fun q _ => (v * q.1, v * q.2)) ?_ ?_ ?_
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    obtain ⟨hA, hB⟩ := Finset.mem_product.1 h1
    rw [mem_dil h] at hA hB h2
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hA, hB⟩, ?_⟩
    simpa [mul_add] using h2
  · intro q _ q' _ hq
    simp only [Prod.mk.injEq] at hq
    exact Prod.ext (by rw [← uv_mul h q.1, ← uv_mul h q'.1, hq.1])
      (by rw [← uv_mul h q.2, ← uv_mul h q'.2, hq.2])
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    obtain ⟨hA, hB⟩ := Finset.mem_product.1 h1
    refine ⟨(u * q.1, u * q.2), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_image_of_mem _ hA
      · exact Finset.mem_image_of_mem _ hB
      · rw [← mul_add]; exact Finset.mem_image_of_mem _ h2
    · simp [vu_mul h]

lemma dft_ind_dil {u v : ZMod p} (h : v * u = 1) (A : Finset (ZMod p)) (s : ZMod p) :
    𝓕 (ind (dil u A)) s = 𝓕 (ind A) (u * s) := by
  classical
  simp only [dft_apply, smul_eq_mul]
  refine Fintype.sum_equiv ⟨fun x => v * x, fun x => u * x, fun x => uv_mul h x,
    fun x => vu_mul h x⟩ _ _ fun x => ?_
  have e : (v * x) * (u * s) = x * s := by
    calc (v * x) * (u * s) = (v * u) * (x * s) := by ring
      _ = x * s := by rw [h, one_mul]
  have hi : ind (dil u A) x = ind A (v * x) := by
    unfold ind
    simp only [mem_dil h]
  simp only [Equiv.coe_fn_mk, hi, e]


/-- **Good length, dilated** (Green's Proposition 5 plus "WLOG `d = 1`"). -/
theorem exists_dil_good [Fact p.Prime] (A : Finset (ZMod p)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {D : ℕ} (hp1 : 1 < p)
    (hbig : (16 * ((D : ℝ) + 1) / Real.sqrt δ) ^ ⌊1 / δ ^ 2⌋₊ < p) :
    ∃ u v : ZMod p, v * u = 1 ∧ ∀ s ∈ spectrum (dil u A) (δ * p),
      circDist s ≤ 1 / (8 * ((D + 1 : ℕ) : ℝ)) *
        Real.sqrt ((δ * p) / ‖𝓕 (ind (dil u A)) s‖) := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hθ : 0 < δ * p := by positivity
  have hAp : (A.card : ℝ) ≤ p := by
    have := Finset.card_le_univ A
    rw [ZMod.card] at this
    exact_mod_cast this
  have hsq : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hsq1 : Real.sqrt δ ≤ 1 := by rw [Real.sqrt_le_one]; exact hδ1
  have hb0 : (1 : ℝ) ≤ 16 * ((D : ℝ) + 1) / Real.sqrt δ := by
    rw [le_div_iff₀ hsq]
    have : (0 : ℝ) ≤ D := by positivity
    nlinarith
  have hcond : (8 * ((2 * (D + 1) : ℕ) : ℝ) * Real.sqrt (A.card / (δ * p))) ^
      ⌊(p : ℝ) * A.card / (δ * p) ^ 2⌋₊ < p := by
    have h1 : Real.sqrt (A.card / (δ * p)) ≤ 1 / Real.sqrt δ := by
      rw [show 1 / Real.sqrt δ = Real.sqrt (1 / δ) by rw [Real.sqrt_div' _ hδ.le, Real.sqrt_one]]
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ hθ hδ]
      nlinarith
    have h2 : 8 * ((2 * (D + 1) : ℕ) : ℝ) * Real.sqrt (A.card / (δ * p)) ≤
        16 * ((D : ℝ) + 1) / Real.sqrt δ := by
      push_cast
      calc 8 * (2 * ((D : ℝ) + 1)) * Real.sqrt (A.card / (δ * p))
          ≤ 8 * (2 * ((D : ℝ) + 1)) * (1 / Real.sqrt δ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have h3 : ⌊(p : ℝ) * A.card / (δ * p) ^ 2⌋₊ ≤ ⌊1 / δ ^ 2⌋₊ := by
      apply Nat.floor_le_floor
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (p : ℝ) * A.card ≤ p * p := mul_le_mul_of_nonneg_left hAp hp0.le
      nlinarith [sq_nonneg (p : ℝ), mul_pos hp0 hp0]
    calc _ ≤ (16 * ((D : ℝ) + 1) / Real.sqrt δ) ^ ⌊(p : ℝ) * A.card / (δ * p) ^ 2⌋₊ :=
          pow_le_pow_left₀ (by positivity) h2 _
      _ ≤ (16 * ((D : ℝ) + 1) / Real.sqrt δ) ^ ⌊1 / δ ^ 2⌋₊ := pow_le_pow_right₀ hb0 h3
      _ < p := hbig
  obtain ⟨d, hd, hgood⟩ := exists_good_length A hθ (2 * (D + 1)) (by omega) hp1 hcond
  refine ⟨d⁻¹, d, mul_inv_cancel₀ hd, fun s hs => ?_⟩
  obtain ⟨hs0, hs1⟩ := mem_spectrum.1 hs
  rw [dft_ind_dil (mul_inv_cancel₀ hd)] at hs1 ⊢
  have hr : d⁻¹ * s ∈ spectrum A (δ * p) := by
    refine mem_spectrum.2 ⟨mul_ne_zero (inv_ne_zero hd) hs0, hs1⟩
  have := hgood _ hr
  rw [show d * (d⁻¹ * s) = s by field_simp] at this
  refine this.trans (le_of_eq ?_)
  push_cast
  ring_nf

end TuriMath.CameronErdos.Lemmas
