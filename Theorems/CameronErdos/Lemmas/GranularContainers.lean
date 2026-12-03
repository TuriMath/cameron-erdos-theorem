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


/-- Subsets of `Z/pZ` of size at most `m`. -/
def egen (p m : ℕ) [NeZero p] : Finset (Finset (ZMod p)) := by
  classical exact (Finset.univ : Finset (ZMod p)).powerset.filter fun E => E.card ≤ m

/-- **Green's Proposition 6 in `Z/pZ`.**  The family of containers. -/
theorem container_zmod [Fact p.Prime] {M D : ℕ} (hM : 0 < M) (hD1 : D * M ≤ p)
    (hD2 : p < (D + 1) * M) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hεD : 8 ≤ ε * D) (hp1 : 1 < p)
    (hbig : (16 * ((D : ℝ) + 1) / Real.sqrt (η ^ 2 * ε ^ 4 / 20000)) ^
      ⌊1 / (η ^ 2 * ε ^ 4 / 20000) ^ 2⌋₊ < p) :
    ∃ F : Finset (Finset (ZMod p)),
      F.card ≤ p * (2 ^ M * (egen p ⌊ε * p⌋₊).card) ∧
      (∀ X ∈ F, (solCount X X X : ℝ) ≤ (η + 3 * ε) * (p : ℝ) ^ 2) ∧
      ∀ A : Finset (ZMod p), solCount A A A = 0 → ∃ X ∈ F, A ⊆ X := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  set δ : ℝ := η ^ 2 * ε ^ 4 / 20000 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    have h1 : η ^ 2 ≤ 1 := by nlinarith
    have h2 : ε ^ 4 ≤ 1 := pow_le_one₀ hε.le hε1
    have : η ^ 2 * ε ^ 4 ≤ 1 := by nlinarith [sq_nonneg η, pow_nonneg hε.le 4]
    rw [hδ]; linarith
  set m := ⌊ε * p⌋₊ with hm
  set idx := ((Finset.univ : Finset (ZMod p)) ×ˢ ((Finset.range M).powerset ×ˢ egen p m)).filter
    (fun t => t.1 ≠ 0 ∧ (solCount (gset p M t.2.1) (gset p M t.2.1) (gset p M t.2.1) : ℝ) ≤
      η * (p : ℝ) ^ 2) with hidx
  refine ⟨idx.image fun t => dil t.1 (gset p M t.2.1 ∪ t.2.2), ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    refine (Finset.card_filter_le _ _).trans ?_
    simp [Finset.card_product, ZMod.card]
  · intro X hX
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨ht1, ht2, ht3⟩ := Finset.mem_filter.1 ht
    obtain ⟨_, ht5⟩ := Finset.mem_product.1 ht1
    obtain ⟨_, hE⟩ := Finset.mem_product.1 ht5
    have hEc : t.2.2.card ≤ m := (Finset.mem_filter.1 hE).2
    have hEr : (t.2.2.card : ℝ) ≤ ε * p := by
      have : (t.2.2.card : ℝ) ≤ m := by exact_mod_cast hEc
      exact this.trans (Nat.floor_le (by positivity))
    have hinv : t.1⁻¹ * t.1 = 1 := inv_mul_cancel₀ ht2
    rw [solCount_dil hinv]
    have h1 := solCount_union_le (gset p M t.2.1) t.2.2
    have h1' : (solCount (gset p M t.2.1 ∪ t.2.2) (gset p M t.2.1 ∪ t.2.2)
        (gset p M t.2.1 ∪ t.2.2) : ℝ) ≤ solCount (gset p M t.2.1) (gset p M t.2.1)
        (gset p M t.2.1) + 3 * t.2.2.card * p := by exact_mod_cast h1
    have : 3 * (t.2.2.card : ℝ) * p ≤ 3 * (ε * p) * p :=
      mul_le_mul_of_nonneg_right (by linarith) hp0.le
    nlinarith
  · intro A hA
    obtain ⟨u, v, huv, hgood⟩ := exists_dil_good A hδ0 hδ1 (D := D) hp1 hbig
    have hA0 : solCount (dil u A) (dil u A) (dil u A) = 0 := by rw [solCount_dil huv]; exact hA
    have hsol := solCount_gset_tset_le hM hD1 hD2 hε hε1 hη hη1 hεD (dil u A) hA0 hgood
    set A0 := dil u A with hA0def
    set T := tset p M ε A0 with hT
    set E := A0 \ gset p M T with hE
    have hEc : E.card ≤ m := by
      refine Nat.le_floor ?_
      exact card_diff_gset_le hM hε.le A0
    have hv0 : v ≠ 0 := by
      rintro rfl; simp at huv
    refine ⟨dil v (gset p M T ∪ E), Finset.mem_image.2 ⟨(v, (T, E)), ?_, rfl⟩, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_product.2 ⟨Finset.mem_powerset.2 (tset_subset M ε A0), ?_⟩⟩, hv0, hsol⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hEc⟩
    · intro a ha
      have hua : u * a ∈ A0 := Finset.mem_image_of_mem _ ha
      have huv' : u * v = 1 := by rw [mul_comm]; exact huv
      rw [mem_dil (u := v) (v := u) huv']
      by_cases hg : u * a ∈ gset p M T
      · exact Finset.mem_union_left _ hg
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hua, hg⟩)

end TuriMath.CameronErdos.Lemmas
