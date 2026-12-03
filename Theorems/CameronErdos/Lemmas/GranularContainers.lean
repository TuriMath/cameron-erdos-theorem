import Mathlib
import Theorems.CameronErdos.Lemmas.GranularDilate

/-!
# Cameron–Erdős, Lemma 4e: the container family in `Z/pZ` (Euler)

Green's Proposition 6 in `Z/pZ`: a family `F` of subsets of `Z/pZ` such that every sum-free
`A ⊆ Z/pZ` lies in a member of `F`, every member has few additive triples, and `|F|` is
`p · 2^M · #{E : |E| ≤ εp}`, i.e. `2^{o(p)}` for the parameters of §3.
-/

namespace TuriMath.CameronErdos.Lemmas

open Finset ZMod

variable {p : ℕ} [NeZero p]

/-- Adding a set `E` creates at most `3 |E| p` new additive triples. -/
lemma solCount_union_le (X E : Finset (ZMod p)) :
    solCount (X ∪ E) (X ∪ E) (X ∪ E) ≤ solCount X X X + 3 * E.card * p := by
  classical
  unfold solCount
  have hsub : ((X ∪ E) ×ˢ (X ∪ E)).filter (fun q : ZMod p × ZMod p => q.1 + q.2 ∈ X ∪ E) ⊆
      ((X ×ˢ X).filter (fun q : ZMod p × ZMod p => q.1 + q.2 ∈ X)) ∪
      ((E ×ˢ (Finset.univ : Finset (ZMod p))) ∪ (((Finset.univ : Finset (ZMod p)) ×ˢ E) ∪
        ((Finset.univ ×ˢ Finset.univ).filter (fun q : ZMod p × ZMod p => q.1 + q.2 ∈ E)))) := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 h1
    rw [Finset.mem_union] at hx hy h2
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  have h3 : ((Finset.univ ×ˢ Finset.univ).filter
      (fun q : ZMod p × ZMod p => q.1 + q.2 ∈ E)).card ≤ E.card * p := by
    have : ((Finset.univ ×ˢ Finset.univ).filter
        (fun q : ZMod p × ZMod p => q.1 + q.2 ∈ E)).card ≤ ((Finset.univ : Finset (ZMod p)) ×ˢ E).card := by
      refine Finset.card_le_card_of_injOn (fun q => (q.1, q.1 + q.2)) ?_ ?_
      · intro q hq
        simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Set.mem_setOf_eq] at hq ⊢
        simpa using hq
      · intro a _ b _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (add_left_cancel (h.1 ▸ h.2))
    simpa [Finset.card_product, ZMod.card, mul_comm] using this
  have h1 : (E ×ˢ (Finset.univ : Finset (ZMod p))).card = E.card * p := by
    simp [Finset.card_product, ZMod.card]
  have h2 : ((Finset.univ : Finset (ZMod p)) ×ˢ E).card = p * E.card := by
    simp [Finset.card_product, ZMod.card]
  have := (Finset.card_union_le (E ×ˢ (Finset.univ : Finset (ZMod p)))
    (((Finset.univ : Finset (ZMod p)) ×ˢ E) ∪
        ((Finset.univ ×ˢ Finset.univ).filter (fun q : ZMod p × ZMod p => q.1 + q.2 ∈ E))))
  have := (Finset.card_union_le ((Finset.univ : Finset (ZMod p)) ×ˢ E)
    ((Finset.univ ×ˢ Finset.univ).filter (fun q : ZMod p × ZMod p => q.1 + q.2 ∈ E)))
  nlinarith


lemma sum_card_cell {M : ℕ} (hM : 0 < M) :
    ∑ i ∈ Finset.range M, (cell p M i).card = p := by
  classical
  have := Finset.card_eq_sum_card_fiberwise (f := lab p M) (s := (Finset.univ : Finset (ZMod p)))
    (t := Finset.range M) (fun x _ => Finset.mem_coe.2 (Finset.mem_range.2 (lab_lt hM x)))
  rw [Finset.card_univ, ZMod.card] at this
  refine Eq.trans ?_ this.symm
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

/-- Green (3): `|A ∖ G(T)| ≤ ε p`. -/
lemma card_diff_gset_le {M : ℕ} (hM : 0 < M) {ε : ℝ} (hε : 0 ≤ ε) (A : Finset (ZMod p)) :
    ((A \ gset p M (tset p M ε A)).card : ℝ) ≤ ε * p := by
  classical
  set T := tset p M ε A with hT
  have h1 := Finset.card_eq_sum_card_fiberwise (f := lab p M) (s := A \ gset p M T)
    (t := Finset.range M) (fun x _ => Finset.mem_coe.2 (Finset.mem_range.2 (lab_lt hM x)))
  have h2 : ∀ i ∈ Finset.range M, (((A \ gset p M T).filter fun x => lab p M x = i).card : ℝ) ≤
      ε * (cell p M i).card := by
    intro i hi
    by_cases hiT : i ∈ T
    · have : ((A \ gset p M T).filter fun x => lab p M x = i) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨_, hx⟩ hxi
        exact hx (mem_gset.2 (hxi ▸ hiT))
      rw [this]; simp; positivity
    · have hlt : (((cell p M i).filter (· ∈ A)).card : ℝ) < ε * (cell p M i).card := by
        by_contra hcon
        push Not at hcon
        exact hiT (Finset.mem_filter.2 ⟨hi, hcon⟩)
      have hsub : ((A \ gset p M T).filter fun x => lab p M x = i) ⊆ (cell p M i).filter (· ∈ A) := by
        intro x hx
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨mem_cell_iff_lab.2 h2, (Finset.mem_sdiff.1 h1).1⟩
      exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ (((cell p M i).filter (· ∈ A)).card : ℝ)).trans hlt.le
  calc ((A \ gset p M T).card : ℝ) = ∑ i ∈ Finset.range M,
        (((A \ gset p M T).filter fun x => lab p M x = i).card : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ i ∈ Finset.range M, ε * (cell p M i).card := Finset.sum_le_sum h2
    _ = ε * p := by
        rw [← Finset.mul_sum]
        congr 1
        exact_mod_cast sum_card_cell hM

end TuriMath.CameronErdos.Lemmas
