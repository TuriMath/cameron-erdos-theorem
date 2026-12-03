import Mathlib

/-!
# Cameron–Erdős, Lemma 5D (part 1): the chain lemma (Euler)

For `c ≥ 1` and a finite `Y ⊆ ℕ`, the weighted sum over `T ⊆ Y` of `2^{-|(T ∪ (T+c)) ∩ Y ∪ S|}`
is at most `(4/3)^{|starts| + |Y|} (2/3)^{|S|}`, where `starts` are the positions of `Y` with no
predecessor `x - c` in `Y`.  Proof by removing the minimum of `Y` (a two-state transfer argument).
-/

namespace TuriMath.CameronErdos.Lemmas.UpperThird

open Finset

/-- Positions of `Y` with no predecessor `x - c` in `Y`. -/
def starts (c : ℕ) (Y : Finset ℕ) : Finset ℕ := Y.filter fun x => ¬ (c ≤ x ∧ x - c ∈ Y)

/-- The weighted sum over `T ⊆ Y`. -/
noncomputable def Phi (c : ℕ) (Y S : Finset ℕ) : ℝ :=
  ∑ T ∈ Y.powerset, (1 / 2 : ℝ) ^ (((T ∪ T.image (· + c)) ∩ Y ∪ S).card)

theorem starts_insert (c : ℕ) (hc : 1 ≤ c) (a : ℕ) (Y : Finset ℕ) (hY : ∀ x ∈ Y, a < x) :
    starts c (insert a Y) = insert a ((starts c Y).erase (a + c)) := by
  ext x
  have haY : a ∉ Y := fun h => lt_irrefl _ (hY a h)
  simp only [starts, mem_filter, mem_insert, mem_erase]
  constructor
  · rintro ⟨hx, hn⟩
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · right
      have hxa := hY x hx
      refine ⟨?_, hx, ?_⟩
      · rintro rfl; apply hn; refine ⟨by omega, ?_⟩; simp
      · rintro ⟨h1, h2⟩; exact hn ⟨h1, Or.inr h2⟩
  · rintro (rfl | ⟨hne, hx, hn⟩)
    · refine ⟨Or.inl rfl, ?_⟩
      rintro ⟨h1, h2⟩
      rcases h2 with h2 | h2
      · omega
      · have := hY _ h2; omega
    · refine ⟨Or.inr hx, ?_⟩
      rintro ⟨h1, h2⟩
      rcases h2 with h2 | h2
      · exact hne (by omega)
      · exact hn ⟨h1, h2⟩

theorem phi_le (c : ℕ) (hc : 1 ≤ c) :
    ∀ Y : Finset ℕ, ∀ S ⊆ starts c Y,
      Phi c Y S ≤ (4 / 3 : ℝ) ^ ((starts c Y).card + Y.card) * (2 / 3 : ℝ) ^ S.card := by
  intro Y
  induction Y using Finset.induction_on_min with
  | empty =>
    intro S hS
    have : S = ∅ := by
      apply Finset.subset_empty.1
      simpa [starts] using hS
    subst this
    simp [Phi, starts]
  | insert a Y hY ih =>
    intro S hS
    have haY : a ∉ Y := fun h => lt_irrefl _ (hY a h)
    have hst := starts_insert c hc a Y hY
    rw [hst] at hS
    -- membership facts about S
    have hS1 : S.erase a ⊆ starts c Y := by
      intro x hx
      have hxS := mem_of_mem_erase hx
      have hxa := ne_of_mem_erase hx
      have := hS hxS
      simp only [mem_insert, mem_erase] at this
      rcases this with h | ⟨_, h⟩
      · exact absurd h hxa
      · exact h
    have hq_notin : a + c ∈ Y → a + c ∉ S := by
      intro _ h
      have := hS h
      simp only [mem_insert, mem_erase] at this
      rcases this with h | ⟨h, _⟩
      · omega
      · exact h rfl
    have hastart : a + c ∈ Y → a + c ∈ starts c Y := by
      intro h
      simp only [starts, mem_filter]
      refine ⟨h, ?_⟩
      rintro ⟨_, h2⟩
      simp only [Nat.add_sub_cancel] at h2
      exact haY h2
    -- term 1
    have T1 : ∀ T ∈ Y.powerset,
        (1 / 2 : ℝ) ^ (((T ∪ T.image (· + c)) ∩ insert a Y ∪ S).card)
          ≤ (1 / 2 : ℝ) ^ (if a ∈ S then 1 else 0) *
            (1 / 2 : ℝ) ^ (((T ∪ T.image (· + c)) ∩ Y ∪ S.erase a).card) := by
      intro T hT
      rw [← pow_add]
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      have hsub : ((T ∪ T.image (· + c)) ∩ Y ∪ S.erase a) ⊆
          ((T ∪ T.image (· + c)) ∩ insert a Y ∪ S) := by
        intro x hx
        simp only [mem_union, mem_inter, mem_insert] at hx ⊢
        rcases hx with ⟨h1, h2⟩ | h
        · exact Or.inl ⟨h1, Or.inr h2⟩
        · exact Or.inr (mem_of_mem_erase h)
      have hanot : a ∉ ((T ∪ T.image (· + c)) ∩ Y ∪ S.erase a) := by
        simp only [mem_union, mem_inter, mem_erase, not_or]
        refine ⟨fun h => haY h.2, fun h => h.1 rfl⟩
      have hnn : (0 : ℝ) ≤ 1 / 2 := by norm_num
      by_cases haS : a ∈ S
      · have : insert a ((T ∪ T.image (· + c)) ∩ Y ∪ S.erase a) ⊆
            ((T ∪ T.image (· + c)) ∩ insert a Y ∪ S) := by
          intro x hx
          rcases mem_insert.1 hx with rfl | hx
          · simp only [mem_union, mem_inter, mem_insert]; exact Or.inr haS
          · exact hsub hx
        have h := card_le_card this
        rw [card_insert_of_notMem hanot] at h
        rw [if_pos haS]; omega
      · rw [if_neg haS]; simpa using card_le_card hsub
    -- term 2
    have key2 : ∀ S' : Finset ℕ, (S' ⊆ insert (a + c) (S.erase a)) → (S' ⊆ Y) →
        ∀ T ∈ Y.powerset,
        (1 / 2 : ℝ) ^ (((insert a T ∪ (insert a T).image (· + c)) ∩ insert a Y ∪ S).card)
          ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (((T ∪ T.image (· + c)) ∩ Y ∪ S').card) := by
      intro S' h2 h3 T hT
      have hTY := mem_powerset.1 hT
      have hsub : insert a ((T ∪ T.image (· + c)) ∩ Y ∪ S') ⊆
          ((insert a T ∪ (insert a T).image (· + c)) ∩ insert a Y ∪ S) := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · simp
        · simp only [mem_union, mem_inter, mem_insert, mem_image] at hx ⊢
          rcases hx with ⟨hx1, hx2⟩ | hx
          · refine Or.inl ⟨?_, Or.inr hx2⟩
            rcases hx1 with h | ⟨y, hy, rfl⟩
            · exact Or.inl (Or.inr h)
            · exact Or.inr ⟨y, Or.inr hy, rfl⟩
          · have := h2 hx
            simp only [mem_insert, mem_erase] at this
            rcases this with rfl | ⟨_, hxS⟩
            · refine Or.inl ⟨Or.inr ⟨a, Or.inl rfl, rfl⟩, ?_⟩
              exact Or.inr (h3 hx)
            · exact Or.inr hxS
      have hanot : a ∉ ((T ∪ T.image (· + c)) ∩ Y ∪ S') := by
        simp only [mem_union, mem_inter, not_or]
        exact ⟨fun h => haY h.2, fun h => haY (h3 h)⟩
      have h := card_le_card hsub
      rw [card_insert_of_notMem hanot] at h
      calc (1 / 2 : ℝ) ^ (((insert a T ∪ (insert a T).image (· + c)) ∩ insert a Y ∪ S).card)
          ≤ (1 / 2 : ℝ) ^ ((((T ∪ T.image (· + c)) ∩ Y ∪ S').card) + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) h
        _ = _ := by rw [pow_succ]; ring
    have main : ∀ S' : Finset ℕ, (S' ⊆ insert (a + c) (S.erase a)) → (S' ⊆ Y) →
        ∑ T ∈ Y.powerset, (1 / 2 : ℝ) ^ (((T ∪ T.image (· + c)) ∩ insert a Y ∪ S).card) +
        ∑ T ∈ Y.powerset, (1 / 2 : ℝ) ^
          ((((insert a T) ∪ (insert a T).image (· + c)) ∩ insert a Y ∪ S).card)
        ≤ (1 / 2 : ℝ) ^ (if a ∈ S then 1 else 0) * Phi c Y (S.erase a)
          + (1 / 2 : ℝ) * Phi c Y S' := by
      intro S' h2 h3
      have := add_le_add (sum_le_sum T1) (sum_le_sum (key2 S' h2 h3))
      refine this.trans (le_of_eq ?_)
      rw [← mul_sum, ← mul_sum]; rfl
    have hSe : (S.erase a).card + (if a ∈ S then 1 else 0) = S.card := by
      split_ifs with h
      · rw [card_erase_of_mem h]; have := card_pos.2 ⟨a, h⟩; omega
      · rw [erase_eq_of_notMem h]; rfl
    have hP : (0 : ℝ) < (4 / 3 : ℝ) ^ ((starts c Y).card + Y.card) := by positivity
    have hQ : (0 : ℝ) < (2 / 3 : ℝ) ^ (S.erase a).card := by positivity
    have hcardY : (insert a Y).card = Y.card + 1 := card_insert_of_notMem haY
    by_cases hq : a + c ∈ Y
    · set S' := insert (a + c) (S.erase a) with hS'
      have hS'c : S'.card = (S.erase a).card + 1 := by
        rw [hS', card_insert_of_notMem]
        intro h
        exact hq_notin hq (mem_of_mem_erase h)
      have hS'st : S' ⊆ starts c Y := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact hastart hq
        · exact hS1 hx
      have hS'Y : S' ⊆ Y := fun x hx => (mem_filter.1 (hS'st hx)).1
      have hcard : (starts c (insert a Y)).card = (starts c Y).card := by
        rw [hst, card_insert_of_notMem, card_erase_of_mem (hastart hq)]
        · have := card_pos.2 ⟨a + c, hastart hq⟩; omega
        · intro h; exact haY (mem_filter.1 (mem_of_mem_erase h)).1
      have e1 := ih (S.erase a) hS1
      have e2 := ih S' hS'st
      have m := main S' subset_rfl hS'Y
      rw [hS'c] at e2
      have goal0 : Phi c (insert a Y) S ≤ (1 / 2 : ℝ) ^ (if a ∈ S then 1 else 0) *
          Phi c Y (S.erase a) + (1 / 2 : ℝ) * Phi c Y S' := by
        unfold Phi; rw [sum_powerset_insert haY]; exact m
      refine goal0.trans ?_
      rw [hcard, hcardY, ← hSe]
      set P := (4 / 3 : ℝ) ^ ((starts c Y).card + Y.card)
      set Q := (2 / 3 : ℝ) ^ (S.erase a).card
      have hPe : (4 / 3 : ℝ) ^ ((starts c Y).card + (Y.card + 1)) = P * (4 / 3) := by
        rw [← add_assoc, pow_succ]
      by_cases haS : a ∈ S
      · rw [if_pos haS, hPe, pow_succ (2 / 3 : ℝ) (S.erase a).card, pow_one]
        rw [pow_succ (2 / 3 : ℝ) (S.erase a).card] at e2
        nlinarith [mul_pos hP hQ]
      · rw [if_neg haS, hPe]
        simp only [add_zero, pow_zero, one_mul]
        rw [pow_succ (2 / 3 : ℝ) (S.erase a).card] at e2
        nlinarith [mul_pos hP hQ]
    · have hS'Y : S.erase a ⊆ Y := fun x hx => (mem_filter.1 (hS1 hx)).1
      have hcard : (starts c (insert a Y)).card = (starts c Y).card + 1 := by
        rw [hst, card_insert_of_notMem, erase_eq_of_notMem]
        · intro h; exact hq (mem_filter.1 h).1
        · intro h; exact haY (mem_filter.1 (mem_of_mem_erase h)).1
      have e1 := ih (S.erase a) hS1
      have m := main (S.erase a) (subset_insert _ _) hS'Y
      have goal0 : Phi c (insert a Y) S ≤ (1 / 2 : ℝ) ^ (if a ∈ S then 1 else 0) *
          Phi c Y (S.erase a) + (1 / 2 : ℝ) * Phi c Y (S.erase a) := by
        unfold Phi; rw [sum_powerset_insert haY]; exact m
      refine goal0.trans ?_
      rw [hcard, hcardY, ← hSe]
      set P := (4 / 3 : ℝ) ^ ((starts c Y).card + Y.card)
      set Q := (2 / 3 : ℝ) ^ (S.erase a).card
      have hPe : (4 / 3 : ℝ) ^ ((starts c Y).card + 1 + (Y.card + 1)) = P * (16 / 9) := by
        rw [show (starts c Y).card + 1 + (Y.card + 1) = ((starts c Y).card + Y.card) + 2 by ring,
          pow_add]; norm_num; rfl
      by_cases haS : a ∈ S
      · rw [if_pos haS, hPe, pow_succ (2 / 3 : ℝ) (S.erase a).card, pow_one]
        nlinarith [mul_pos hP hQ]
      · rw [if_neg haS, hPe]
        simp only [add_zero, pow_zero, one_mul]
        nlinarith [mul_pos hP hQ]

end TuriMath.CameronErdos.Lemmas.UpperThird
