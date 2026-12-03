import Mathlib
import Theorems.CameronErdos.Lemmas.Prop7.Popular

/-!
# Cameron–Erdős, Lemma 5C (5): good endpoints (Euler)

Green, arXiv:math/0304058, proof of Proposition 7 (via Lemma 9).  Call `a ∈ A` *good* if fewer than
`16 μ N` elements `b ∈ A` have `a - b` unpopular (level `32 μ² N`).  At most `4 μ N` elements are
not good.  Taking `m` the least and `M` the greatest good element, all but `4 μ N + 1` elements of
`A` lie in `(m, M]`, and all but `36 μ N + 1` of them lie in the set `B` of elements `a ∈ (m, M]`
with `a - m` and `a - M` both popular.
-/

namespace TuriMath.CameronErdos.Lemmas.Prop7

open Finset

theorem endpoints {A : Finset ℤ} {N : ℕ} {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 16)
    (hA : A ⊆ Finset.Icc 1 (N : ℤ)) (hcard : 4 * μ * N < #A) :
    ∃ m M : ℤ, m ∈ A ∧ M ∈ A ∧
      (#(A.filter fun a => ¬(m < a ∧ a ≤ M)) : ℝ) ≤ 4 * μ * N + 1 ∧
      (#A : ℝ) ≤ #(A.filter fun a => m < a ∧ a ≤ M ∧ a - m ∈ pop A (32 * μ ^ 2 * N) ∧
          a - M ∈ pop A (32 * μ ^ 2 * N)) + 36 * μ * N + 1 := by
  classical
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      have : A = ∅ := by simpa using hA
      subst this; simp at hcard
    · exact_mod_cast h
  set K1 : ℝ := 32 * μ ^ 2 * N with hK1
  have hK1pos : 0 < K1 := by positivity
  set D1 := pop A K1 with hD1
  have hU : ∀ a ∈ A, ∀ b ∈ A, a - b ∈ Finset.Icc (1 - (N : ℤ)) (N - 1) := by
    intro a ha b hb
    have h1 := mem_Icc.1 (hA ha); have h2 := mem_Icc.1 (hA hb)
    rw [mem_Icc]; omega
  have hUc : (#(Finset.Icc (1 - (N : ℤ)) (N - 1)) : ℝ) ≤ 2 * N := by
    rw [Int.card_Icc]
    have : ((N : ℤ) - 1 + 1 - (1 - N)).toNat ≤ 2 * N := by omega
    exact_mod_cast this
  have hbad : (#((A ×ˢ A).filter fun p => p.1 - p.2 ∉ D1) : ℝ) ≤ 64 * μ ^ 2 * N ^ 2 := by
    have := card_bad_le (S := A) hK1pos hU
    refine this.trans ?_
    calc K1 * #(Finset.Icc (1 - (N : ℤ)) (N - 1)) ≤ K1 * (2 * N) := by gcongr
      _ = 64 * μ ^ 2 * N ^ 2 := by rw [hK1]; ring
  have hr : (0 : ℝ) < 16 * μ * N := by positivity
  have hhigh := card_highdeg_mul_le (S := A) (fun a b => a - b ∉ D1) hbad hr
  set deg : ℤ → ℝ := fun a => (#(A.filter fun b => a - b ∉ D1) : ℝ) with hdeg
  set good := A.filter (fun a => deg a < 16 * μ * N) with hgood
  have hnongood : (#(A.filter fun a => ¬ deg a < 16 * μ * N) : ℝ) ≤ 4 * μ * N := by
    have h3 : (#(A.filter fun a => 16 * μ * N ≤ deg a) : ℝ) * (16 * μ * N) ≤ 64 * μ ^ 2 * N ^ 2 := hhigh
    have : (#(A.filter fun a => 16 * μ * N ≤ deg a) : ℝ) ≤ 4 * μ * N := by
      by_contra h
      push_neg at h
      nlinarith
    simpa [not_lt] using this
  have hgoodcard : (#good : ℝ) + #(A.filter fun a => ¬ deg a < 16 * μ * N) = #A := by
    have : #good + #(A.filter fun a => ¬ deg a < 16 * μ * N) = #A :=
      Finset.card_filter_add_card_filter_not (fun a => deg a < 16 * μ * N)
    exact_mod_cast this
  have hgne : good.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < #good := by linarith
    exact_mod_cast this
  set m := good.min' hgne with hm
  set M := good.max' hgne with hM
  have hmg : m ∈ good := Finset.min'_mem _ _
  have hMg : M ∈ good := Finset.max'_mem _ _
  have hgood_le : ∀ a ∈ good, m ≤ a ∧ a ≤ M :=
    fun a ha => ⟨Finset.min'_le _ _ ha, Finset.le_max' _ _ ha⟩
  have hsymm : ∀ x a : ℤ, a - x ∈ D1 ↔ x - a ∈ D1 := by
    intro x a
    constructor
    · intro h; have := neg_mem_pop hK1pos h; rwa [neg_sub] at this
    · intro h; have := neg_mem_pop hK1pos h; rwa [neg_sub] at this
  have hbadx : ∀ x ∈ good, (#(A.filter fun a => a - x ∉ D1) : ℝ) < 16 * μ * N := by
    intro x hx
    have := (mem_filter.1 hx).2
    simp only [hdeg] at this
    have e : A.filter (fun a => a - x ∉ D1) = A.filter (fun b => x - b ∉ D1) :=
      Finset.filter_congr fun a _ => not_congr (hsymm x a)
    rw [e]; exact this
  refine ⟨m, M, (mem_filter.1 hmg).1, (mem_filter.1 hMg).1, ?_, ?_⟩
  · have hsub : A.filter (fun a => ¬(m < a ∧ a ≤ M)) ⊆
        A.filter (fun a => ¬ deg a < 16 * μ * N) ∪ {m} := by
      intro a ha
      obtain ⟨haA, hna⟩ := mem_filter.1 ha
      by_cases hag : a ∈ good
      · have := hgood_le a hag
        have : a = m := by
          by_contra hne
          exact hna ⟨lt_of_le_of_ne this.1 (Ne.symm hne), this.2⟩
        simp [this]
      · apply mem_union_left
        refine mem_filter.2 ⟨haA, ?_⟩
        intro h; exact hag (mem_filter.2 ⟨haA, h⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : (#(A.filter fun a => ¬(m < a ∧ a ≤ M)) : ℝ) ≤
        #(A.filter fun a => ¬ deg a < 16 * μ * N) + 1 := by
      exact_mod_cast this.trans (by simp)
    linarith
  · set Bset := A.filter (fun a => m < a ∧ a ≤ M ∧ a - m ∈ D1 ∧ a - M ∈ D1) with hBset
    have hsub : A ⊆ Bset ∪ (A.filter fun a => ¬(m < a ∧ a ≤ M)) ∪
        (A.filter fun a => a - m ∉ D1) ∪ (A.filter fun a => a - M ∉ D1) := by
      intro a ha
      by_cases h1 : m < a ∧ a ≤ M
      · by_cases h2 : a - m ∈ D1
        · by_cases h3 : a - M ∈ D1
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_filter.2 ⟨ha, h1.1, h1.2, h2, h3⟩)))
          · exact mem_union_right _ (mem_filter.2 ⟨ha, h3⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨ha, h2⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨ha, h1⟩)))
    have h0 := card_le_card hsub
    have e1 := card_union_le (Bset ∪ (A.filter fun a => ¬(m < a ∧ a ≤ M)) ∪
        (A.filter fun a => a - m ∉ D1)) (A.filter fun a => a - M ∉ D1)
    have e2 := card_union_le (Bset ∪ (A.filter fun a => ¬(m < a ∧ a ≤ M)))
        (A.filter fun a => a - m ∉ D1)
    have e3 := card_union_le Bset (A.filter fun a => ¬(m < a ∧ a ≤ M))
    have h4 : (#A : ℝ) ≤ #Bset + #(A.filter fun a => ¬(m < a ∧ a ≤ M)) +
        #(A.filter fun a => a - m ∉ D1) + #(A.filter fun a => a - M ∉ D1) := by
      exact_mod_cast (by omega :
        #A ≤ #Bset + #(A.filter fun a => ¬(m < a ∧ a ≤ M)) +
          #(A.filter fun a => a - m ∉ D1) + #(A.filter fun a => a - M ∉ D1))
    have h5 := hbadx m hmg
    have h6 := hbadx M hMg
    have h7 : (#(A.filter fun a => ¬(m < a ∧ a ≤ M)) : ℝ) ≤ 4 * μ * N + 1 := by
      have hsub : A.filter (fun a => ¬(m < a ∧ a ≤ M)) ⊆
          A.filter (fun a => ¬ deg a < 16 * μ * N) ∪ {m} := by
        intro a ha
        obtain ⟨haA, hna⟩ := mem_filter.1 ha
        by_cases hag : a ∈ good
        · have := hgood_le a hag
          have : a = m := by
            by_contra hne
            exact hna ⟨lt_of_le_of_ne this.1 (Ne.symm hne), this.2⟩
          simp [this]
        · apply mem_union_left
          refine mem_filter.2 ⟨haA, ?_⟩
          intro h; exact hag (mem_filter.2 ⟨haA, h⟩)
      have := (card_le_card hsub).trans (card_union_le _ _)
      have h2 : (#(A.filter fun a => ¬(m < a ∧ a ≤ M)) : ℝ) ≤
          #(A.filter fun a => ¬ deg a < 16 * μ * N) + 1 := by
        exact_mod_cast this.trans (by simp)
      linarith
    linarith

end TuriMath.CameronErdos.Lemmas.Prop7
