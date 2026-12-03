import Mathlib
import Theorems.CameronErdos.A

/-!
# Cameron–Erdős, Lemma 5A (part 1): the pairing count (Euler)

Green, arXiv:math/0304058, Corollary 13: if a sum-free `A` contains `t`, then for every `x` with
`x, x + t ∈ A` we would have `x + t = x + t`, a solution of `a + b = c`.  So among `k` disjoint pairs
`{x, x + t}` inside `S`, a set avoiding `t`-pairs has only 3 choices per pair.
-/

namespace TuriMath.CameronErdos.Lemmas

open Finset Pointwise

/-- Subsets of `S` containing no pair `{x, x + t}` with `x ∈ I`: at most `3^|I| 2^(|S| - 2|I|)`,
stated multiplicatively to avoid natural subtraction. -/
theorem card_pairFree_mul_le (t : ℕ) (ht : 0 < t) :
    ∀ (I S : Finset ℕ), (∀ x ∈ I, x ∈ S ∧ x + t ∈ S) → (∀ x ∈ I, ∀ y ∈ I, y ≠ x + t) →
      (S.powerset.filter fun A => ∀ x ∈ I, ¬ (x ∈ A ∧ x + t ∈ A)).card * 4 ^ I.card
        ≤ 3 ^ I.card * 2 ^ S.card := by
  classical
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro S _ _
    simp
  | insert i I hi ih =>
    intro S hS hdisj
    have hiS : i ∈ S ∧ i + t ∈ S := hS i (mem_insert_self _ _)
    have hne : i ≠ i + t := by omega
    set P : Finset ℕ := {i, i + t} with hP
    have hPc : P.card = 2 := by rw [hP, card_pair hne]
    have hPS : P ⊆ S := by
      intro y hy; simp only [hP, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl <;> tauto
    set S' := S \ P with hS'
    have hS'c : S'.card + 2 = S.card := by
      rw [hS', card_sdiff_of_subset hPS, hPc]; have := card_le_card hPS; omega
    have hIS : ∀ x ∈ I, x ∈ S' ∧ x + t ∈ S' := by
      intro x hx
      have h1 := hS x (mem_insert_of_mem hx)
      have h2 := hdisj i (mem_insert_self _ _) x (mem_insert_of_mem hx)
      have h3 := hdisj x (mem_insert_of_mem hx) i (mem_insert_self _ _)
      have hxi : x ≠ i := fun h => hi (h ▸ hx)
      simp only [hS', mem_sdiff, hP, mem_insert, mem_singleton, not_or]
      refine ⟨⟨h1.1, ?_, ?_⟩, h1.2, ?_, ?_⟩ <;> omega
    have hdI : ∀ x ∈ I, ∀ y ∈ I, y ≠ x + t :=
      fun x hx y hy => hdisj x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    have key := ih S' hIS hdI
    set Q : Finset (Finset ℕ) := P.powerset.erase P with hQ
    have hQc : Q.card = 3 := by
      rw [hQ, card_erase_of_mem (mem_powerset.2 subset_rfl), card_powerset, hPc]; norm_num
    have hmap : (S.powerset.filter fun A => ∀ x ∈ insert i I, ¬ (x ∈ A ∧ x + t ∈ A)).card
        ≤ ((S'.powerset.filter fun A => ∀ x ∈ I, ¬ (x ∈ A ∧ x + t ∈ A)) ×ˢ Q).card := by
      refine card_le_card_of_injOn (fun A => (A \ P, A ∩ P)) ?_ ?_
      · intro A hA
        simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq, mem_insert, forall_eq_or_imp] at hA
        simp only [coe_product, coe_filter, mem_powerset, Set.mem_ofPred_eq, Set.mem_prod,
          mem_coe, hQ, mem_erase, ne_eq]
        refine ⟨⟨sdiff_subset_sdiff hA.1 subset_rfl, fun x hx hxA => hA.2.2 x hx
          ⟨(mem_sdiff.1 hxA.1).1, (mem_sdiff.1 hxA.2).1⟩⟩, ?_, inter_subset_right⟩
        intro h
        apply hA.2.1
        have h1 : i ∈ A ∩ P := by rw [h]; simp [hP]
        have h2 : i + t ∈ A ∩ P := by rw [h]; simp [hP]
        exact ⟨(mem_inter.1 h1).1, (mem_inter.1 h2).1⟩
      · intro A _ B _ h
        simp only [Prod.mk.injEq] at h
        ext y
        by_cases hy : y ∈ P
        · have := congrArg (fun C => y ∈ C) h.2; simpa [hy] using this
        · have := congrArg (fun C => y ∈ C) h.1; simpa [hy] using this
    rw [card_product, hQc] at hmap
    rw [card_insert_of_notMem hi]
    have h1 := Nat.mul_le_mul_right (4 ^ (I.card + 1)) hmap
    have e : 3 ^ (I.card + 1) * 2 ^ S.card = (3 ^ I.card * 2 ^ S'.card) * 12 := by
      rw [← hS'c]; ring
    rw [e]
    generalize hY : (S'.powerset.filter fun A => ∀ x ∈ I, ¬ (x ∈ A ∧ x + t ∈ A)).card = Y at h1
    have key2 : Y * 4 ^ I.card ≤ 3 ^ I.card * 2 ^ S'.card := by rw [← hY]; convert key
    have h2 := Nat.mul_le_mul_right 12 key2
    have h3 := le_trans h1 (le_trans (le_of_eq (by ring : Y * 3 * 4 ^ (I.card + 1) = (Y * 4 ^ I.card) * 12)) h2)
    convert h3 using 3
    congr

/-- Sum-free subsets `A` of `S` containing `t`: at most `3^|I| 2^(|S| - 2|I|)` of them, for `k = |I|`
disjoint pairs `{x, x + t} ⊆ S`.  (Green, Cor. 13, pairing step.) -/
theorem card_sumFree_contains_mul_le (t : ℕ) (ht : 0 < t) (I S : Finset ℕ)
    (hS : ∀ x ∈ I, x ∈ S ∧ x + t ∈ S) (hdisj : ∀ x ∈ I, ∀ y ∈ I, y ≠ x + t) :
    (S.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧ t ∈ A).card * 4 ^ I.card
      ≤ 3 ^ I.card * 2 ^ S.card := by
  classical
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (card_pairFree_mul_le t ht I S hS hdisj)
  intro A hA
  simp only [mem_filter, mem_powerset] at hA ⊢
  obtain ⟨hAS, hsf, htA⟩ := hA
  refine ⟨hAS, fun x _ ⟨h1, h2⟩ => ?_⟩
  have : x + t ∈ A + A := Finset.add_mem_add h1 htA
  exact Finset.disjoint_left.1 hsf this h2

end TuriMath.CameronErdos.Lemmas
