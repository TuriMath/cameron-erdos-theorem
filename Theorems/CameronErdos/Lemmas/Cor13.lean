import Mathlib
import Theorems.CameronErdos.A
import Theorems.CameronErdos.Lemmas.Cor13Count
import Theorems.CameronErdos.Lemmas.Prop7.Main
import Theorems.CameronErdos.Lemmas.GranularFamily

/-!
# Cameron–Erdős, Lemma 5E (part 4): the per-container bound (Euler)

For a container `B ⊆ [N]` with at most `μ⁴ N²` additive triples (`μ = 10⁻⁵`), the sum-free subsets
`A ⊆ B` that have an even element *and* an element `m ≤ N / 3` number at most `(N + 1) · 2^{0.499 N}`.

Cases (Green, Cor. 13, in the form we need):
* `|B| < 0.495 N`: trivial, `2^{|B|}`;
* `|B| ≥ 0.495 N`, Prop. 7 "few evens": `A` has an even element `t`; pairing the odd numbers
  by `t` (`count_even_class`);
* `|B| ≥ 0.495 N`, Prop. 7 "interval": `A` has an element `m ≤ N/3`, `B` lies, up to `5μN`
  elements, in an interval of length `≈ N/2`; pairing `{x, x + m}` inside the interval (`count_interval`).
-/

namespace TuriMath.CameronErdos.Lemmas

open Finset

private theorem rpow2_le {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- **Per-container bound.** -/
theorem per_container {N : ℕ} (hN : 1000000 ≤ N) {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 N)
    (htr : (triples B : ℝ) ≤ (1 / 100000 : ℝ) ^ 4 * (N : ℝ) ^ 2) :
    ((B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧ (∃ x ∈ A, Even x) ∧
        ∃ m ∈ A, 3 * m ≤ N).card : ℝ)
      ≤ ((N : ℝ) + 1) * (2 : ℝ) ^ ((499 / 1000 : ℝ) * N) := by
  classical
  have hx : (1000000 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((499 / 1000 : ℝ) * N) := by positivity
  by_cases hsmall : (#B : ℝ) < 99 / 200 * N
  · have h1 : (B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧ (∃ x ∈ A, Even x) ∧
        ∃ m ∈ A, 3 * m ≤ N).card ≤ 2 ^ #B := by
      refine (card_filter_le _ _).trans ?_
      rw [card_powerset]
    have h2 : (((B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧ (∃ x ∈ A, Even x) ∧
        ∃ m ∈ A, 3 * m ≤ N).card : ℕ) : ℝ) ≤ (2 : ℝ) ^ (#B : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast h1
    refine h2.trans ?_
    calc (2 : ℝ) ^ (#B : ℝ) ≤ (2 : ℝ) ^ ((499 / 1000 : ℝ) * N) := rpow2_le (by linarith)
      _ ≤ _ := by nlinarith
  rw [not_lt] at hsmall
  have hcard12 : (12 / 25 : ℝ) * N ≤ #B := by linarith
  have hμN : 1 ≤ (1 / 100000 : ℝ) * N := by linarith
  rcases Prop7.prop7_nat (by norm_num) (by norm_num) hμN hB htr hcard12 with
    ⟨a, b, hlen, hexc⟩ | hev
  · -- interval case
    set L : ℕ := max 1 a.toNat with hLdef
    set U : ℕ := min N b.toNat with hUdef
    have hout : B \ Icc L U = B.filter fun x : ℕ => (x : ℤ) ∉ Finset.Icc a b := by
      ext x
      simp only [mem_sdiff, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hxB, hx2⟩
        have := Finset.mem_Icc.1 (hB hxB)
        refine ⟨hxB, ?_⟩
        intro h
        apply hx2
        omega
      · rintro ⟨hxB, hx2⟩
        have := Finset.mem_Icc.1 (hB hxB)
        refine ⟨hxB, ?_⟩
        intro h
        apply hx2
        omega
    have he : ((B \ Icc L U).card : ℝ) ≤ 5 * (1 / 100000 : ℝ) * N := by
      rw [hout]; exact hexc
    have hBJ : #B ≤ (B \ Icc L U).card + (Icc L U).card := by
      have := card_sdiff_add_card_inter B (Icc L U)
      have h2 : #(B ∩ Icc L U) ≤ (Icc L U).card := card_le_card inter_subset_right
      omega
    have hBJr : (#B : ℝ) ≤ ((B \ Icc L U).card : ℝ) + ((Icc L U).card : ℝ) := by exact_mod_cast hBJ
    have hJpos : 1 ≤ (Icc L U).card := by
      have : (0 : ℝ) < ((Icc L U).card : ℝ) := by linarith
      exact_mod_cast this
    rw [Nat.card_Icc] at hJpos
    have hLU : L ≤ U := by omega
    have hJle : ((U + 1 - L : ℕ) : ℝ) ≤ ((b - a : ℤ) : ℝ) + 1 := by
      have h1 : ((U + 1 - L : ℕ) : ℤ) ≤ (b - a) + 1 := by omega
      have h2 : (((U + 1 - L : ℕ) : ℤ) : ℝ) ≤ (((b - a) + 1 : ℤ) : ℝ) := Int.cast_le.2 h1
      push_cast at h2 ⊢
      linarith
    have hsub : (B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧ (∃ x ∈ A, Even x) ∧
        ∃ m ∈ A, 3 * m ≤ N) ⊆ (Icc 1 (N / 3)).biUnion fun m =>
          B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧ m ∈ A := by
      intro A hA
      simp only [mem_filter, mem_powerset, mem_biUnion, mem_Icc] at hA ⊢
      obtain ⟨hAB, hsf, _, m, hmA, hm3⟩ := hA
      have := Finset.mem_Icc.1 (hB (hAB hmA))
      exact ⟨m, ⟨this.1, by omega⟩, hAB, hsf, hmA⟩
    have hper : ∀ m ∈ Icc 1 (N / 3),
        (((B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧ m ∈ A).card : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ ((499 / 1000 : ℝ) * N) := by
      intro m hm
      have hm' := mem_Icc.1 hm
      obtain ⟨k, hk, hcnt⟩ := count_interval B L U m (by omega) (by omega)
      have hr := real_pair_bound hcnt
      refine hr.trans (rpow2_le ?_)
      have hk' : ((U + 1 - L : ℕ) : ℝ) ≤ (m : ℝ) + 2 * k := by
        exact_mod_cast (by omega : U + 1 - L ≤ m + 2 * k)
      have hm3 : (m : ℝ) ≤ N / 3 := by
        have : 3 * m ≤ N := by omega
        have h : (3 : ℝ) * m ≤ N := by exact_mod_cast this
        linarith
      push_cast
      rw [Nat.card_Icc] at hBJr
      nlinarith
    calc _ ≤ (((Icc 1 (N / 3)).biUnion fun m =>
          B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧ m ∈ A).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ((∑ m ∈ Icc 1 (N / 3), (B.powerset.filter fun A =>
            TuriMath.CameronErdos.A.SumFree A ∧ m ∈ A).card : ℕ) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ = ∑ m ∈ Icc 1 (N / 3), (((B.powerset.filter fun A =>
            TuriMath.CameronErdos.A.SumFree A ∧ m ∈ A).card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ∑ _m ∈ Icc 1 (N / 3), (2 : ℝ) ^ ((499 / 1000 : ℝ) * N) := Finset.sum_le_sum hper
      _ = ((N / 3 : ℕ) : ℝ) * (2 : ℝ) ^ ((499 / 1000 : ℝ) * N) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp
      _ ≤ _ := by
          have : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
            have : (N / 3 : ℕ) ≤ N := Nat.div_le_self _ _
            have : ((N / 3 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
            linarith
          exact mul_le_mul_of_nonneg_right this h2pos.le
  · -- few evens
    have hsub : (B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧ (∃ x ∈ A, Even x) ∧
        ∃ m ∈ A, 3 * m ≤ N) ⊆
        (B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧ ∃ x ∈ A, Even x) := by
      intro A hA
      simp only [mem_filter] at hA ⊢
      exact ⟨hA.1, hA.2.1, hA.2.2.1⟩
    have h1 := count_even_class N B hB
    have hj : ((N : ℝ) - 12) / 8 ≤ (((N - 5) / 8 : ℕ) : ℝ) := by
      have : N ≤ 8 * ((N - 5) / 8) + 12 := by omega
      have h : (N : ℝ) ≤ 8 * (((N - 5) / 8 : ℕ) : ℝ) + 12 := by exact_mod_cast this
      linarith
    have hhalf : (((N + 1) / 2 : ℕ) : ℝ) ≤ ((N : ℝ) + 1) / 2 := by
      have : (((N + 1) / 2 : ℕ) : ℝ) * 2 ≤ N + 1 := by exact_mod_cast Nat.div_mul_le_self (N + 1) 2
      linarith
    have hev : ((B.filter Even).card : ℝ) ≤ 42 * (1 / 100000 : ℝ) * N := hev
    have hE : ((B.filter Even).card : ℝ) ≤ (N : ℝ) + 1 := by linarith
    have hE0 : (0 : ℝ) ≤ ((B.filter Even).card : ℝ) := by positivity
    calc _ ≤ ((B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧ ∃ x ∈ A, Even x).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ _ := h1
      _ ≤ ((N : ℝ) + 1) * (2 : ℝ) ^ ((499 / 1000 : ℝ) * N) := by
          have h3 : (2 : ℝ) ^ ((B.filter Even).card : ℝ) *
              (2 : ℝ) ^ ((((N + 1) / 2 : ℕ) : ℝ) - 2 / 5 * (((N - 5) / 8 : ℕ) : ℝ))
              ≤ (2 : ℝ) ^ ((499 / 1000 : ℝ) * N) := by
            rw [← Real.rpow_add (by norm_num)]
            exact rpow2_le (by linarith)
          calc _ = ((B.filter Even).card : ℝ) * ((2 : ℝ) ^ ((B.filter Even).card : ℝ) *
              (2 : ℝ) ^ ((((N + 1) / 2 : ℕ) : ℝ) - 2 / 5 * (((N - 5) / 8 : ℕ) : ℝ))) := by ring
            _ ≤ _ := mul_le_mul hE h3 (by positivity) (by linarith)

end TuriMath.CameronErdos.Lemmas
