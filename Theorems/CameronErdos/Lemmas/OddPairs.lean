import Mathlib
import Theorems.CameronErdos.A
import Theorems.CameronErdos.Lemmas.PairGeneral

/-!
# Cameron–Erdős, Lemma 5E (part 2): odd-like sets (Euler)

Green's Cor. 13, odd-like case.  If a sum-free `A ⊆ [N]` contains an even `t`, its odd part `C`
avoids the pairs `{x, x + t}` and `{x, t - x}` (since `x + t` and `x + (t - x)` would be sums
landing on... `t`'s translates / `t` itself).  For every even `t ∈ [2, N]` one can find about
`N / 8` disjoint such pairs among the odd numbers of `[N]`.
-/

namespace TuriMath.CameronErdos.Lemmas

open Finset

/-- The odd numbers of `[1, N]`. -/
def oddSet (N : ℕ) : Finset ℕ := (range ((N + 1) / 2)).image fun k => 2 * k + 1

theorem mem_oddSet {N x : ℕ} : x ∈ oddSet N ↔ ∃ k, k < (N + 1) / 2 ∧ 2 * k + 1 = x := by
  simp [oddSet]

theorem card_oddSet (N : ℕ) : (oddSet N).card = (N + 1) / 2 := by
  unfold oddSet
  rw [card_image_of_injective _ (fun a b h => by simpa using h), card_range]

/-- `C` has no two elements differing by `t` and none summing to `t`. -/
def NoT (t : ℕ) (C : Finset ℕ) : Prop :=
  (∀ x ∈ C, x + t ∉ C) ∧ (∀ x ∈ C, ∀ y ∈ C, x + y ≠ t)

instance (t : ℕ) (C : Finset ℕ) : Decidable (NoT t C) := by unfold NoT; infer_instance

theorem NoT.mono {t : ℕ} {A C : Finset ℕ} (h : C ⊆ A) (hA : NoT t A) : NoT t C :=
  ⟨fun x hx hxt => hA.1 x (h hx) (h hxt), fun x hx y hy => hA.2 x (h hx) y (h hy)⟩

/-- A sum-free set containing `t` satisfies `NoT t`. -/
theorem NoT.of_sumFree {t : ℕ} {A : Finset ℕ} (hA : TuriMath.CameronErdos.A.SumFree A)
    (ht : t ∈ A) : NoT t A := by
  refine ⟨fun x hx hxt => ?_, fun x hx y hy hxy => ?_⟩
  · exact Finset.disjoint_left.1 hA (Finset.add_mem_add hx ht) hxt
  · exact Finset.disjoint_left.1 hA (Finset.add_mem_add hx hy) (hxy ▸ ht)

/-- **Odd pairing.** For even `t ∈ [2, N]` the subsets `C` of the odd numbers of `[N]` with `NoT t C`
satisfy `#C · 4^j ≤ 3^j · 2^{|odds|}` for some `j` with `N ≤ 8 j + 5`. -/
theorem odd_pair_count (N t : ℕ) (ht : Even t) (h2 : 2 ≤ t) (htN : t ≤ N) :
    ∃ j : ℕ, N ≤ 8 * j + 5 ∧
      ((oddSet N).powerset.filter fun C => NoT t C).card * 4 ^ j
        ≤ 3 ^ j * 2 ^ (oddSet N).card := by
  classical
  obtain ⟨s, hs⟩ := ht
  by_cases hcase : 2 * t ≤ N
  · -- translation pairs
    set D : Finset ℕ := (range ((N - t) / 2)).image fun k => 2 * k + 1 with hD
    have hDmem : ∀ x, x ∈ D ↔ ∃ k, k < (N - t) / 2 ∧ 2 * k + 1 = x := by
      intro x; simp [hD]
    have hDc : D.card = (N - t) / 2 := by
      rw [hD, card_image_of_injective _ (fun a b h => by simpa using h), card_range]
    obtain ⟨I, hID, hIc, hIdisj⟩ := exists_half_matching t 1 (by omega) D
      (fun x hx => by obtain ⟨k, _, rfl⟩ := (hDmem x).1 hx; omega)
      (fun x hx hx1 => by
        obtain ⟨k, hk, rfl⟩ := (hDmem x).1 hx
        exact (hDmem _).2 ⟨k - s, by omega, by omega⟩)
    have key := card_pairFree_f_mul_le (fun x => x + t) I (oddSet N)
      (fun x hx => by
        obtain ⟨k, hk, rfl⟩ := (hDmem x).1 (hID hx)
        exact ⟨mem_oddSet.2 ⟨k, by omega, rfl⟩, mem_oddSet.2 ⟨k + s, by omega, by omega⟩⟩)
      hIdisj (fun x _ y _ h => by simpa using h)
    refine ⟨I.card, by omega, le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) key⟩
    intro C hC
    simp only [mem_filter, mem_powerset] at hC ⊢
    exact ⟨hC.1, fun x _ hx => hC.2.1 x hx.1 hx.2⟩
  · -- reflection pairs
    set I : Finset ℕ := (range (t / 4)).image fun k => 2 * k + 1 with hI
    have hImem : ∀ x, x ∈ I ↔ ∃ k, k < t / 4 ∧ 2 * k + 1 = x := by
      intro x; simp [hI]
    have hIc : I.card = t / 4 := by
      rw [hI, card_image_of_injective _ (fun a b h => by simpa using h), card_range]
    have key := card_pairFree_f_mul_le (fun x => t - x) I (oddSet N)
      (fun x hx => by
        obtain ⟨k, hk, rfl⟩ := (hImem x).1 hx
        refine ⟨mem_oddSet.2 ⟨k, by omega, rfl⟩, mem_oddSet.2 ⟨s - k - 1, by omega, by omega⟩⟩)
      (fun x hx y hy => by
        obtain ⟨k, hk, rfl⟩ := (hImem x).1 hx
        obtain ⟨k', hk', rfl⟩ := (hImem y).1 hy
        omega)
      (fun x hx y hy h => by
        obtain ⟨k, hk, rfl⟩ := (hImem x).1 hx
        obtain ⟨k', hk', rfl⟩ := (hImem y).1 hy
        omega)
    refine ⟨I.card, by omega, le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) key⟩
    intro C hC
    simp only [mem_filter, mem_powerset] at hC ⊢
    refine ⟨hC.1, fun x hx hx2 => ?_⟩
    obtain ⟨k, hk, rfl⟩ := (hImem x).1 hx
    exact hC.2.2 (2 * k + 1) hx2.1 (t - (2 * k + 1)) hx2.2 (by omega)

end TuriMath.CameronErdos.Lemmas
