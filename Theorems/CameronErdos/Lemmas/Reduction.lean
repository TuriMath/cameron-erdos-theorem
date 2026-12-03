import Mathlib
import Theorems.CameronErdos.A
import Theorems.CameronErdos.Lemmas.FourierCounting

/-!
# Cameron–Erdős, Lemma 1: transfer from `[N]` to `Z/pZ` (Euler)

Green (arXiv:math/0304058) §3 works on `G = Z/pZ` with `p ∈ [2N, 4N]` prime and regards
`A ⊆ [N]` as a subset of `Z/pZ` "in the obvious manner". §2 of the paper is only a strategy
outline, so this transfer is the whole "reduction". It is **exact**: for `p > 2N` there is no
wrap-around in `A + A`, so a subset of `[N]` is sum-free iff its image in `Z/pZ` is. Hence there is
no loss at all (no polynomial factor), which settles the concern on the issue: the near-extremal
sets can be counted in `[N]` with constant-factor loss, and the exponentially-slack part is
counted in `Z/pZ` (Lemma 2 and Green §§3–5).

Results:
* `exists_prime_lt_le`: a prime `p` with `2N < p ≤ 4N` (Bertrand).
* `sumFree_image_cast_iff`: `A ⊆ [N]` sum-free ↔ its image in `ZMod p` is sum-free.
* `solCount_eq_zero_iff`: `Lemmas.solCount B B B = 0 ↔ SumFree B` (links to Lemma 2).
* `count_le_card_sumFree_zmod`: `count N ≤` number of sum-free subsets of `ZMod p` inside the
  image of `[N]`.
-/

namespace TuriMath.CameronErdos.Lemmas

open Finset Pointwise

/-- Sum-free in an arbitrary additive group, same shape as `A.SumFree`. -/
def SumFreeG {G : Type*} [Add G] [DecidableEq G] (B : Finset G) : Prop := Disjoint (B + B) B

instance {G : Type*} [Add G] [DecidableEq G] (B : Finset G) : Decidable (SumFreeG B) := by
  unfold SumFreeG; infer_instance

/-- Bertrand: for `N ≥ 1` there is a prime `p` with `2N < p ≤ 4N`. -/
theorem exists_prime_lt_le {N : ℕ} (hN : N ≠ 0) : ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  exact ⟨p, hp, h1, by omega⟩

theorem solCount_eq_zero_iff {n : ℕ} [NeZero n] (B : Finset (ZMod n)) :
    solCount B B B = 0 ↔ SumFreeG B := by
  classical
  unfold solCount SumFreeG
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.disjoint_left]
  constructor
  · intro h x hx hxB
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hx
    exact h (x := (a, b)) (Finset.mem_product.2 ⟨ha, hb⟩) hxB
  · intro h ⟨a, b⟩ hab hc
    exact h (Finset.add_mem_add (Finset.mem_product.1 hab).1 (Finset.mem_product.1 hab).2) hc

/-- The natural-number cast is injective on `[1, N]` when `p > N`. -/
lemma cast_injOn {N p : ℕ} (hp : N < p) :
    Set.InjOn (fun n : ℕ => (n : ZMod p)) (Finset.Icc 1 N : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  have := (ZMod.natCast_eq_natCast_iff' a b p).1 hab
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- **Transfer.** For `p > 2N` and `A ⊆ [N]`: `A` is sum-free iff its image in `Z/pZ` is. -/
theorem sumFree_image_cast_iff {N p : ℕ} [NeZero p] (hp : 2 * N < p) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) :
    TuriMath.CameronErdos.A.SumFree A ↔ SumFreeG (A.image (fun n : ℕ => (n : ZMod p))) := by
  classical
  unfold TuriMath.CameronErdos.A.SumFree SumFreeG
  simp only [Finset.disjoint_left, Finset.mem_image]
  have hle : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N := fun a ha => Finset.mem_Icc.1 (hA ha)
  have inj : ∀ a ∈ A, ∀ c : ℕ, 1 ≤ c → c ≤ 2 * N → (a : ZMod p) = c → a = c := by
    intro a ha c _ hc h
    have := (ZMod.natCast_eq_natCast_iff' a c p).1 h
    have := hle a ha
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at *
  constructor
  · rintro h _ hx ⟨c, hc, hcab⟩
    obtain ⟨_, ha', _, hb', rfl⟩ := Finset.mem_add.1 hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    have hab : ((a + b : ℕ) : ZMod p) = c := by push_cast; exact hcab.symm
    have := inj c hc (a + b) (by have := hle a ha; omega)
      (by have := hle a ha; have := hle b hb; omega) hab.symm
    exact h (a := a + b) (Finset.add_mem_add ha hb) (this ▸ hc)
  · intro h x hx hxA
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hx
    refine h (a := ((a + b : ℕ) : ZMod p)) ?_ ⟨a + b, hxA, rfl⟩
    have := Finset.add_mem_add (Finset.mem_image_of_mem (fun n : ℕ => (n : ZMod p)) ha)
      (Finset.mem_image_of_mem (fun n : ℕ => (n : ZMod p)) hb)
    simpa using this

/-- **Lemma 1 (reduction).** For `p > 2N`, the number of sum-free subsets of `[N]` is at most the
number of sum-free subsets of `Z/pZ` contained in the image of `[N]`. (In fact equality holds;
only `≤` is needed.) -/
theorem count_le_card_sumFree_zmod {N p : ℕ} [NeZero p] (hp : 2 * N < p) :
    TuriMath.CameronErdos.A.count N ≤
      (((Finset.Icc 1 N).image (fun n : ℕ => (n : ZMod p))).powerset.filter SumFreeG).card := by
  classical
  unfold TuriMath.CameronErdos.A.count
  refine Finset.card_le_card_of_injOn (fun A => A.image (fun n : ℕ => (n : ZMod p))) ?_ ?_
  · intro A hA
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powerset] at hA ⊢
    exact ⟨Finset.image_subset_image hA.1, (sumFree_image_cast_iff hp hA.1).1 hA.2⟩
  · intro A hA B hB h
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powerset] at hA hB
    have hinj := cast_injOn (N := N) (p := p) (by omega)
    have key : ∀ X Y : Finset ℕ, X ⊆ Finset.Icc 1 N → Y ⊆ Finset.Icc 1 N →
        X.image (fun n : ℕ => (n : ZMod p)) = Y.image (fun n : ℕ => (n : ZMod p)) → X ⊆ Y := by
      intro X Y hX hY hxy a ha
      have : (a : ZMod p) ∈ Y.image (fun n : ℕ => (n : ZMod p)) := hxy ▸ Finset.mem_image_of_mem _ ha
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 this
      have := hinj (by exact_mod_cast hY hb) (by exact_mod_cast hX ha) hba
      exact this ▸ hb
    exact Finset.Subset.antisymm (key A B hA.1 hB.1 h) (key B A hB.1 hA.1 h.symm)

end TuriMath.CameronErdos.Lemmas
