import Mathlib
import Theorems.CameronErdos.A

/-!
# Cameron–Erdős, Lemma 5E (part 1): general pair-avoidance counting (Euler)

Generalises `PairCounting` from the pairs `{x, x + t}` to pairs `{x, f x}` (translations and
reflections `x ↦ t - x`), and shows that translation pairs can be chosen to cover half of a
"translation-closed" set.
-/

namespace TuriMath.CameronErdos.Lemmas

open Finset

/-- Subsets of `S` containing none of the disjoint pairs `{x, f x}`, `x ∈ I`:
at most `3^|I| 2^(|S| - 2|I|)`, stated multiplicatively. -/
theorem card_pairFree_f_mul_le (f : ℕ → ℕ) :
    ∀ (I S : Finset ℕ), (∀ x ∈ I, x ∈ S ∧ f x ∈ S) → (∀ x ∈ I, ∀ y ∈ I, y ≠ f x) →
      (∀ x ∈ I, ∀ y ∈ I, f x = f y → x = y) →
      (S.powerset.filter fun A => ∀ x ∈ I, ¬ (x ∈ A ∧ f x ∈ A)).card * 4 ^ I.card
        ≤ 3 ^ I.card * 2 ^ S.card := by
  classical
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro S _ _ _
    simp
  | insert i I hi ih =>
    intro S hS hdisj hinj
    have hiS : i ∈ S ∧ f i ∈ S := hS i (mem_insert_self _ _)
    have hne : i ≠ f i := fun h => hdisj i (mem_insert_self _ _) i (mem_insert_self _ _) h
    set P : Finset ℕ := {i, f i} with hP
    have hPc : P.card = 2 := by rw [hP, card_pair hne]
    have hPS : P ⊆ S := by
      intro y hy; simp only [hP, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl <;> tauto
    set S' := S \ P with hS'
    have hS'c : S'.card + 2 = S.card := by
      rw [hS', card_sdiff_of_subset hPS, hPc]; have := card_le_card hPS; omega
    have hIS : ∀ x ∈ I, x ∈ S' ∧ f x ∈ S' := by
      intro x hx
      have h1 := hS x (mem_insert_of_mem hx)
      have h2 := hdisj i (mem_insert_self _ _) x (mem_insert_of_mem hx)
      have h3 := hdisj x (mem_insert_of_mem hx) i (mem_insert_self _ _)
      have hxi : x ≠ i := fun h => hi (h ▸ hx)
      have h4 : f x ≠ f i := fun h => hxi (hinj x (mem_insert_of_mem hx) i (mem_insert_self _ _) h)
      simp only [hS', mem_sdiff, hP, mem_insert, mem_singleton, not_or]
      exact ⟨⟨h1.1, hxi, fun h => h2 h⟩, h1.2, fun h => h3 h.symm, h4⟩
    have hdI : ∀ x ∈ I, ∀ y ∈ I, y ≠ f x :=
      fun x hx y hy => hdisj x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    have hinjI : ∀ x ∈ I, ∀ y ∈ I, f x = f y → x = y :=
      fun x hx y hy => hinj x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    have key := ih S' hIS hdI hinjI
    set Q : Finset (Finset ℕ) := P.powerset.erase P with hQ
    have hQc : Q.card = 3 := by
      rw [hQ, card_erase_of_mem (mem_powerset.2 subset_rfl), card_powerset, hPc]; norm_num
    have hmap : (S.powerset.filter fun A => ∀ x ∈ insert i I, ¬ (x ∈ A ∧ f x ∈ A)).card
        ≤ ((S'.powerset.filter fun A => ∀ x ∈ I, ¬ (x ∈ A ∧ f x ∈ A)) ×ˢ Q).card := by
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
        have h2 : f i ∈ A ∩ P := by rw [h]; simp [hP]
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
    generalize hY : (S'.powerset.filter fun A => ∀ x ∈ I, ¬ (x ∈ A ∧ f x ∈ A)).card = Y at h1
    have key2 : Y * 4 ^ I.card ≤ 3 ^ I.card * 2 ^ S'.card := by rw [← hY]; convert key
    have h2 := Nat.mul_le_mul_right 12 key2
    have h3 := le_trans h1 (le_trans (le_of_eq (by ring : Y * 3 * 4 ^ (I.card + 1) = (Y * 4 ^ I.card) * 12)) h2)
    convert h3 using 3
    congr

/-- Splitting a family of subsets of `B` along `J`: the part outside `J` is free. -/
theorem card_filter_powerset_le_split (B J : Finset ℕ) (P : Finset ℕ → Prop) [DecidablePred P]
    (hP : ∀ A C : Finset ℕ, C ⊆ A → P A → P C) :
    (B.powerset.filter P).card ≤ 2 ^ (B \ J).card * (J.powerset.filter P).card := by
  classical
  have : (B.powerset.filter P).card ≤ ((B \ J).powerset ×ˢ (J.powerset.filter P)).card := by
    refine card_le_card_of_injOn (fun A => (A \ J, A ∩ J)) ?_ ?_
    · intro A hA
      simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hA
      simp only [coe_product, coe_filter, mem_powerset, Set.mem_ofPred_eq, Set.mem_prod,
        mem_coe]
      exact ⟨sdiff_subset_sdiff hA.1 subset_rfl, inter_subset_right, hP A _ inter_subset_left hA.2⟩
    · intro A _ B' _ h
      simp only [Prod.mk.injEq] at h
      ext y
      by_cases hy : y ∈ J
      · have := congrArg (fun C => y ∈ C) h.2; simpa [hy] using this
      · have := congrArg (fun C => y ∈ C) h.1; simpa [hy] using this
  rw [card_product, card_powerset] at this
  exact this

/-- A half-sized set of "bottoms" of disjoint translation pairs `{x, x + m}`, inside a
translation-closed set `D` (closed under `x ↦ x - m` when `x ≥ base + m`). -/
theorem exists_half_matching (m base : ℕ) (hm : 0 < m) (D : Finset ℕ)
    (hb : ∀ x ∈ D, base ≤ x) (hcl : ∀ x ∈ D, base + m ≤ x → x - m ∈ D) :
    ∃ I ⊆ D, D.card ≤ 2 * I.card ∧ ∀ x ∈ I, ∀ y ∈ I, y ≠ x + m := by
  classical
  have hodd : ∀ x ∈ D, ¬ Even ((x - base) / m) → base + m ≤ x := by
    intro x hx hxo
    have hxb := hb x hx
    have hq : 1 ≤ (x - base) / m := by
      rcases Nat.eq_zero_or_pos ((x - base) / m) with h | h
      · rw [h] at hxo; exact absurd (by decide) hxo
      · exact h
    have := (Nat.le_div_iff_mul_le hm).1 hq
    omega
  refine ⟨D.filter fun x => Even ((x - base) / m), filter_subset _ _, ?_, ?_⟩
  · have h1 : (D.filter fun x => ¬ Even ((x - base) / m)).card
        ≤ (D.filter fun x => Even ((x - base) / m)).card := by
      refine card_le_card_of_injOn (fun x => x - m) ?_ ?_
      · intro x hx
        simp only [coe_filter, Set.mem_ofPred_eq] at hx
        simp only [coe_filter, Set.mem_ofPred_eq]
        obtain ⟨hxD, hxo⟩ := hx
        have hxm := hodd x hxD hxo
        refine ⟨hcl x hxD hxm, ?_⟩
        have hxb := hb x hxD
        have : (x - base) / m = (x - m - base) / m + 1 := by
          have h2 : x - base = (x - m - base) + m := by omega
          conv_lhs => rw [h2, Nat.add_div_right _ hm]
        rw [this] at hxo
        simpa [Nat.even_add_one] using hxo
      · intro x hx y hy h
        simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
        have hxm := hodd x hx.1 hx.2
        have hym := hodd y hy.1 hy.2
        simp only at h
        omega
    have h2 := card_filter_add_card_filter_not (s := D) (fun x => Even ((x - base) / m))
    omega
  · intro x hx y hy hyx
    simp only [mem_filter] at hx hy
    have hxb := hb x hx.1
    have : (y - base) / m = (x - base) / m + 1 := by
      have h2 : y - base = (x - base) + m := by omega
      rw [h2, Nat.add_div_right _ hm]
    rw [this] at hy
    exact (Nat.even_add_one.1 hy.2) hx.2

end TuriMath.CameronErdos.Lemmas
