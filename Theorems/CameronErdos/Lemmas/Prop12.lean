import Mathlib
import Theorems.CameronErdos.A
import Theorems.CameronErdos.Lemmas.Containers
import Theorems.CameronErdos.Lemmas.Prop7.Main

/-!
# Cameron–Erdős, Lemma 5A (part 2): `count N ≤ 2^{(1/2 + δ) N}` (Euler)

Green's Proposition 12: a set `B ⊆ [N]` with at most `μ⁴ N²` additive triples has at most
`(1/2 + 42 μ) N + 1` elements (from Proposition 7), so the container family of Proposition 6 gives
the exponent `1/2 + o(1)`.
-/

namespace TuriMath.CameronErdos.Lemmas

open Finset

/-- Sets with few additive triples have at most `(1/2 + 42μ)N + 1` elements. -/
theorem card_le_of_few_triples {N : ℕ} {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 10000)
    (hN : 1 ≤ μ * N) {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 N)
    (htr : (triples B : ℝ) ≤ μ ^ 4 * (N : ℝ) ^ 2) :
    (#B : ℝ) ≤ (1 / 2 + 42 * μ) * N + 1 := by
  classical
  by_cases hsmall : (#B : ℝ) < 12 / 25 * N
  · have : (0 : ℝ) ≤ μ * N := by positivity
    nlinarith
  push_neg at hsmall
  have hNpos : (0 : ℝ) ≤ N := by positivity
  rcases Prop7.prop7_nat hμ hμ1 hN hB htr hsmall with ⟨a, b, hlen, hexc⟩ | hev
  · -- interval case
    have h1 : #(B.filter fun x : ℕ => (x : ℤ) ∈ Finset.Icc a b) ≤ (b + 1 - a).toNat := by
      calc #(B.filter fun x : ℕ => (x : ℤ) ∈ Finset.Icc a b)
          ≤ #(Finset.Icc a b) := by
            refine card_le_card_of_injOn (fun x : ℕ => (x : ℤ)) ?_ Nat.cast_injective.injOn
            intro x hx
            simp only [coe_filter, Set.mem_ofPred_eq, mem_filter] at hx
            exact hx.2
        _ = (b + 1 - a).toNat := Int.card_Icc a b
    have h2 : (#B : ℝ) = #(B.filter fun x : ℕ => (x : ℤ) ∈ Finset.Icc a b)
        + #(B.filter fun x : ℕ => (x : ℤ) ∉ Finset.Icc a b) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not _).symm
    by_cases hab : b + 1 - a ≤ 0
    · have : (b + 1 - a).toNat = 0 := by omega
      rw [this] at h1
      have h3 : #(B.filter fun x : ℕ => (x : ℤ) ∈ Finset.Icc a b) = 0 := by omega
      have : (0 : ℝ) ≤ μ * N := by positivity
      rw [h3] at h2
      push_cast at h2
      nlinarith
    · push_neg at hab
      have h3 : ((b + 1 - a).toNat : ℝ) = ((b - a : ℤ) : ℝ) + 1 := by
        have : ((b + 1 - a).toNat : ℤ) = b - a + 1 := by omega
        have h := congrArg (fun z : ℤ => (z : ℝ)) this
        simp only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_one] at h
        push_cast
        linarith
      have h4 : (#(B.filter fun x : ℕ => (x : ℤ) ∈ Finset.Icc a b) : ℝ) ≤ ((b - a : ℤ) : ℝ) + 1 := by
        rw [← h3]; exact_mod_cast h1
      have : (0 : ℝ) ≤ μ * N := by positivity
      nlinarith
  · -- few evens
    have hodd : #(B.filter fun x : ℕ => ¬ Even x) ≤ (N + 1) / 2 := by
      calc #(B.filter fun x : ℕ => ¬ Even x)
          ≤ #((Finset.range ((N + 1) / 2)).image fun k => 2 * k + 1) := by
            apply card_le_card
            intro x hx
            simp only [mem_filter] at hx
            have h1 := Finset.mem_Icc.1 (hB hx.1)
            obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 hx.2
            simp only [mem_image, mem_range]
            exact ⟨k, by omega, by omega⟩
        _ ≤ #(Finset.range ((N + 1) / 2)) := card_image_le
        _ = (N + 1) / 2 := card_range _
    have h2 : (#B : ℝ) = #(B.filter fun x : ℕ => Even x) + #(B.filter fun x : ℕ => ¬ Even x) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not _).symm
    have h3 : (#(B.filter fun x : ℕ => ¬ Even x) : ℝ) ≤ ((N : ℝ) + 1) / 2 := by
      have : ((#(B.filter fun x : ℕ => ¬ Even x) : ℕ) : ℝ) ≤ (((N + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast hodd
      refine this.trans ?_
      have : (((N + 1) / 2 : ℕ) : ℝ) * 2 ≤ N + 1 := by exact_mod_cast Nat.div_mul_le_self (N + 1) 2
      linarith
    nlinarith

/-- **Green's Proposition 12.** For every `δ > 0`, eventually `count N ≤ 2^{(1/2 + δ) N}`. -/
theorem count_le_two_pow {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (TuriMath.CameronErdos.A.count N : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 + δ) * N) := by
  classical
  set μ : ℝ := min (δ / 200) (1 / 10000) with hμ
  have hμ0 : 0 < μ := lt_min (by positivity) (by norm_num)
  have hμ1 : μ ≤ 1 / 10000 := min_le_right _ _
  have hμ2 : μ ≤ δ / 200 := min_le_left _ _
  obtain ⟨N₁, hN₁⟩ := container_family (η := μ ^ 4) (γ := δ / 4) (by positivity) (by positivity)
  refine ⟨max N₁ (max (⌈1 / μ⌉₊) (⌈2 / δ⌉₊)), fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : ⌈1 / μ⌉₊ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3 : ⌈2 / δ⌉₊ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNμ : 1 ≤ μ * N := by
    have : 1 / μ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN2)
    rw [div_le_iff₀ hμ0] at this; linarith
  have hNδ : 2 ≤ δ * N := by
    have : 2 / δ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN3)
    rw [div_le_iff₀ hδ] at this; linarith
  obtain ⟨F, hFc, hFB, hFcov⟩ := hN₁ N hN1
  have hsub : (Finset.Icc 1 N).powerset.filter TuriMath.CameronErdos.A.SumFree ⊆
      F.biUnion Finset.powerset := by
    intro A hA
    simp only [mem_filter, mem_powerset] at hA
    obtain ⟨B, hB, hAB⟩ := hFcov A hA.1 hA.2
    exact mem_biUnion.2 ⟨B, hB, mem_powerset.2 hAB⟩
  have hcount : TuriMath.CameronErdos.A.count N ≤ ∑ B ∈ F, 2 ^ #B := by
    unfold TuriMath.CameronErdos.A.count
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    simp [card_powerset]
  have hbound : ∀ B ∈ F, (2 : ℝ) ^ (#B : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 + 42 * μ) * N + 1) := by
    intro B hB
    obtain ⟨h1, h2⟩ := hFB B hB
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (card_le_of_few_triples hμ0 hμ1 hNμ h1 h2)
  have hFcard : (F.card : ℝ) ≤ (2 : ℝ) ^ (δ / 4 * N) := hFc
  calc (TuriMath.CameronErdos.A.count N : ℝ) ≤ ((∑ B ∈ F, 2 ^ #B : ℕ) : ℝ) := by exact_mod_cast hcount
    _ = ∑ B ∈ F, (2 : ℝ) ^ (#B : ℝ) := by
        push_cast; refine Finset.sum_congr rfl fun B _ => ?_; rw [Real.rpow_natCast]
    _ ≤ ∑ _B ∈ F, (2 : ℝ) ^ ((1 / 2 + 42 * μ) * N + 1) := Finset.sum_le_sum hbound
    _ = (F.card : ℝ) * (2 : ℝ) ^ ((1 / 2 + 42 * μ) * N + 1) := by simp
    _ ≤ (2 : ℝ) ^ (δ / 4 * N) * (2 : ℝ) ^ ((1 / 2 + 42 * μ) * N + 1) := by gcongr
    _ = (2 : ℝ) ^ (δ / 4 * N + ((1 / 2 + 42 * μ) * N + 1)) := by
        rw [← Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ) ^ ((1 / 2 + δ) * N) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : (0 : ℝ) ≤ N := by positivity
        nlinarith

end TuriMath.CameronErdos.Lemmas
