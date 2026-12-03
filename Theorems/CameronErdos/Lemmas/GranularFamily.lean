import Mathlib
import Theorems.CameronErdos.Lemmas.GranularContainers
import Theorems.CameronErdos.Lemmas.Reduction

/-!
# Cameron–Erdős, Lemma 4f: containers inside `[N]` (Euler)

Transfer of `container_zmod` from `Z/pZ` to subsets of `[N] = {1, …, N}` (`p > 2N` prime), and the
counting estimate for the family of small error sets.
-/

namespace TuriMath.CameronErdos.Lemmas

open Finset ZMod

/-- The number of additive triples `(x, y, x + y)` with `x, y, x + y ∈ B` in a set of naturals. -/
def triples (B : Finset ℕ) : ℕ := ((B ×ˢ B).filter fun q => q.1 + q.2 ∈ B).card

section nat
variable {N p : ℕ} [NeZero p]

/-- The part of a subset of `Z/pZ` lying in `[N]`. -/
def toNat (N p : ℕ) [NeZero p] (X : Finset (ZMod p)) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n => (n : ZMod p) ∈ X

lemma toNat_subset (X : Finset (ZMod p)) : toNat N p X ⊆ Finset.Icc 1 N := Finset.filter_subset _ _

lemma triples_toNat_le (hp : 2 * N < p) (X : Finset (ZMod p)) :
    triples (toNat N p X) ≤ solCount X X X := by
  classical
  unfold triples solCount
  have hinj := cast_injOn (N := N) (p := p) (by omega)
  refine Finset.card_le_card_of_injOn (fun q => ((q.1 : ZMod p), (q.2 : ZMod p))) ?_ ?_
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq, toNat, Finset.mem_filter] at hq ⊢
    obtain ⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, _, h3⟩ := hq
    exact ⟨⟨h1, h2⟩, by simpa using h3⟩
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq, toNat, Finset.mem_filter,
      Prod.mk.injEq] at ha hb hab
    have h1 := hinj (by simpa using ha.1.1.1) (by simpa using hb.1.1.1) hab.1
    have h2 := hinj (by simpa using ha.1.2.1) (by simpa using hb.1.2.1) hab.2
    exact Prod.ext h1 h2

lemma subset_toNat_of_image {A : Finset ℕ} {X : Finset (ZMod p)} (hA : A ⊆ Finset.Icc 1 N)
    (h : A.image (fun n : ℕ => (n : ZMod p)) ⊆ X) : A ⊆ toNat N p X := by
  intro a ha
  exact Finset.mem_filter.2 ⟨hA ha, h (Finset.mem_image_of_mem _ ha)⟩

/-- **Containers in `[N]`.**  Transfer of `container_zmod`. -/
theorem container_nat (hp : 2 * N < p) (F : Finset (Finset (ZMod p))) {T : ℝ}
    (hF : ∀ X ∈ F, (solCount X X X : ℝ) ≤ T)
    (hcov : ∀ A : Finset (ZMod p), solCount A A A = 0 → ∃ X ∈ F, A ⊆ X) :
    ∃ F' : Finset (Finset ℕ), F'.card ≤ F.card ∧
      (∀ B ∈ F', B ⊆ Finset.Icc 1 N ∧ (triples B : ℝ) ≤ T) ∧
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → TuriMath.CameronErdos.A.SumFree A → ∃ B ∈ F', A ⊆ B := by
  classical
  refine ⟨F.image (toNat N p), Finset.card_image_le, ?_, ?_⟩
  · intro B hB
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hB
    refine ⟨toNat_subset X, ?_⟩
    have := triples_toNat_le (N := N) hp X
    exact (by exact_mod_cast this : (triples (toNat N p X) : ℝ) ≤ solCount X X X).trans (hF X hX)
  · intro A hA hsf
    have h1 := (sumFree_image_cast_iff hp hA).1 hsf
    have h2 := (solCount_eq_zero_iff _).2 h1
    obtain ⟨X, hX, hAX⟩ := hcov _ h2
    exact ⟨toNat N p X, Finset.mem_image_of_mem _ hX, subset_toNat_of_image hA hAX⟩

end nat

/-- **Counting small sets**: `#{E ⊆ Z/pZ : |E| ≤ m} ≤ (1 + x)^p / x^m` for `0 < x ≤ 1`. -/
lemma egen_card_le {p : ℕ} [NeZero p] (m : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ((egen p m).card : ℝ) ≤ (1 + x) ^ p / x ^ m := by
  classical
  rw [le_div_iff₀ (by positivity)]
  have h1 := Finset.sum_pow_mul_eq_add_pow x (1 : ℝ) (Finset.univ : Finset (ZMod p))
  simp only [one_pow, mul_one, Finset.card_univ, ZMod.card] at h1
  rw [add_comm x 1] at h1
  rw [← h1]
  unfold egen
  calc ((Finset.filter (fun E : Finset (ZMod p) => E.card ≤ m) Finset.univ.powerset).card : ℝ) * x ^ m
      = ∑ _E ∈ Finset.filter (fun E : Finset (ZMod p) => E.card ≤ m) Finset.univ.powerset, x ^ m := by
        simp
    _ ≤ ∑ E ∈ Finset.filter (fun E : Finset (ZMod p) => E.card ≤ m) Finset.univ.powerset, x ^ E.card :=
        Finset.sum_le_sum fun E hE => pow_le_pow_of_le_one hx.le hx1 (Finset.mem_filter.1 hE).2
    _ ≤ ∑ E ∈ Finset.univ.powerset, x ^ E.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity

end TuriMath.CameronErdos.Lemmas
