import Mathlib

/-!
# Cameron–Erdős, Lemma 5C (1): popular differences (Euler)

Green, arXiv:math/0304058, §4 (Lemmas 8 and 9).  For a finite set `S` in an abelian group, the
*popular differences at level `K`* are the `d` with at least `K` representations `d = a - b`,
`a, b ∈ S`.  We prove generic counting facts (few bad pairs, few high-degree vertices) and
Lemma 8: a set `A ⊆ [N]` with few additive triples has `|D(A,K)| + 2|A| ≤ 2N + 2τ/K + 1`.
-/

namespace TuriMath.CameronErdos.Lemmas.Prop7

open Finset

section generic
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The number of representations `d = a - b` with `a, b ∈ S`. -/
def rep (S : Finset G) (d : G) : ℕ := #((S ×ˢ S).filter fun p => p.1 - p.2 = d)

/-- The `K`-popular differences of `S`. -/
noncomputable def pop (S : Finset G) (K : ℝ) : Finset G :=
  ((S ×ˢ S).image fun p => p.1 - p.2).filter fun d => K ≤ (rep S d : ℝ)

lemma rep_pos_iff {S : Finset G} {d : G} : 0 < rep S d ↔ ∃ a ∈ S, ∃ b ∈ S, a - b = d := by
  unfold rep
  rw [Finset.card_pos]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    simp only [mem_filter, mem_product] at h
    exact ⟨a, h.1.1, b, h.1.2, h.2⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨(a, b), by simp [ha, hb, h]⟩

lemma mem_pop {S : Finset G} {K : ℝ} (hK : 0 < K) {d : G} :
    d ∈ pop S K ↔ K ≤ (rep S d : ℝ) := by
  unfold pop
  rw [mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have h0 : 0 < rep S d := by
      have : (0 : ℝ) < rep S d := lt_of_lt_of_le hK h
      exact_mod_cast this
    obtain ⟨a, ha, b, hb, hab⟩ := rep_pos_iff.1 h0
    exact mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, hab⟩

lemma pop_mono {S : Finset G} {K K' : ℝ} (hK : 0 < K) (h : K ≤ K') : pop S K' ⊆ pop S K := by
  intro d hd
  rw [mem_pop (hK.trans_le h)] at hd
  rw [mem_pop hK]
  exact h.trans hd

lemma rep_neg (S : Finset G) (d : G) : rep S (-d) = rep S d := by
  unfold rep
  refine Finset.card_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
    rw [← neg_sub, hp.2, neg_neg]
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
    rw [← hp.2]; abel
  · intro p _; rfl
  · intro p _; rfl

lemma neg_mem_pop {S : Finset G} {K : ℝ} (hK : 0 < K) {d : G} (h : d ∈ pop S K) : -d ∈ pop S K := by
  rw [mem_pop hK] at h ⊢
  rwa [rep_neg]

/-- Few pairs have an unpopular difference: at most `K` per possible difference. -/
lemma card_bad_le {S U : Finset G} {K : ℝ} (hK : 0 < K) (hU : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ U) :
    (#((S ×ˢ S).filter fun p => p.1 - p.2 ∉ pop S K) : ℝ) ≤ K * #U := by
  classical
  have hmaps : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 - p.2 ∉ pop S K),
      (fun p : G × G => p.1 - p.2) p ∈ U.filter (· ∉ pop S K) := by
    intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨hU _ hp.1.1 _ hp.1.2, hp.2⟩
  have h1 := Finset.card_eq_sum_card_fiberwise hmaps
  have h2 : ∀ d ∈ U.filter (· ∉ pop S K),
      #(((S ×ˢ S).filter fun p => p.1 - p.2 ∉ pop S K).filter fun p => p.1 - p.2 = d) = rep S d := by
    intro d hd
    unfold rep
    congr 1
    ext p
    simp only [mem_filter, mem_product, mem_filter] at hd ⊢
    constructor
    · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, h' ▸ hd.2⟩, h'⟩
  rw [Finset.sum_congr rfl h2] at h1
  have h3 : ∀ d ∈ U.filter (· ∉ pop S K), (rep S d : ℝ) ≤ K := by
    intro d hd
    have := (mem_filter.1 hd).2
    rw [mem_pop hK] at this
    exact (not_le.1 this).le
  calc (#((S ×ˢ S).filter fun p => p.1 - p.2 ∉ pop S K) : ℝ)
      = ∑ d ∈ U.filter (· ∉ pop S K), (rep S d : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ d ∈ U.filter (· ∉ pop S K), K := Finset.sum_le_sum h3
    _ = K * #(U.filter (· ∉ pop S K)) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ K * #U := by
      gcongr
      exact Finset.filter_subset _ _

end generic

section degree
variable {X : Type*} [DecidableEq X]

/-- Few vertices have high degree in a graph with few bad pairs. -/
lemma card_highdeg_mul_le {S : Finset X} (P : X → X → Prop) [∀ a b, Decidable (P a b)] {B0 r : ℝ}
    (hB : (#((S ×ˢ S).filter fun p => P p.1 p.2) : ℝ) ≤ B0) (hr : 0 < r) :
    (#(S.filter fun a => r ≤ (#(S.filter fun b => P a b) : ℝ)) : ℝ) * r ≤ B0 := by
  have h1 : #((S ×ˢ S).filter fun p => P p.1 p.2) = ∑ a ∈ S, #(S.filter fun b => P a b) := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
  have h2 : ((∑ a ∈ S, #(S.filter fun b => P a b) : ℕ) : ℝ) ≥
      ∑ a ∈ S.filter (fun a => r ≤ (#(S.filter fun b => P a b) : ℝ)), (#(S.filter fun b => P a b) : ℝ) := by
    push_cast
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have h3 : ∑ a ∈ S.filter (fun a => r ≤ (#(S.filter fun b => P a b) : ℝ)), r ≤
      ∑ a ∈ S.filter (fun a => r ≤ (#(S.filter fun b => P a b) : ℝ)), (#(S.filter fun b => P a b) : ℝ) :=
    Finset.sum_le_sum fun a ha => (mem_filter.1 ha).2
  rw [Finset.sum_const, nsmul_eq_mul] at h3
  rw [h1] at hB
  linarith

end degree

section lemma8

/-- **Lemma 8** (Green).  If `A ⊆ [1, N]` has at most `τ` additive triples `(b, d, b + d)`, then the
`K`-popular differences satisfy `|D(A,K)| + 2|A| ≤ 2N + 2τ/K + 1`. -/
theorem lemma8 {A : Finset ℤ} {N : ℕ} (hA : A ⊆ Finset.Icc 1 (N : ℤ)) {τ K : ℝ} (hK : 0 < K)
    (hτ : (#((A ×ˢ A).filter fun q => q.1 + q.2 ∈ A) : ℝ) ≤ τ) :
    (#(pop A K) : ℝ) + 2 * #A ≤ 2 * N + 2 * τ / K + 1 := by
  classical
  set P := pop A K with hP
  set Pp := P.filter (fun d => 0 < d) with hPp
  set Pn := P.filter (fun d => d < 0) with hPn
  set P0 := P.filter (fun d => d = 0) with hP0
  have hsplit : #P = #Pp + #Pn + #P0 := by
    have h1 : P = Pp ∪ Pn ∪ P0 := by
      ext d
      simp only [hPp, hPn, hP0, mem_union, mem_filter]
      constructor
      · intro h
        rcases lt_trichotomy d 0 with h' | h' | h'
        · exact Or.inl (Or.inr ⟨h, h'⟩)
        · exact Or.inr ⟨h, h'⟩
        · exact Or.inl (Or.inl ⟨h, h'⟩)
      · rintro ((h | h) | h) <;> exact h.1
    have hd1 : Disjoint Pp Pn := by
      rw [Finset.disjoint_filter]; intro d _ h1 h2; omega
    have hd2 : Disjoint (Pp ∪ Pn) P0 := by
      rw [Finset.disjoint_union_left]
      constructor <;> (rw [Finset.disjoint_filter]; intro d _ h1 h2; omega)
    conv_lhs => rw [h1]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hneg : #Pn = #Pp := by
    refine Finset.card_bij' (fun d _ => -d) (fun d _ => -d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [hPn, hPp, mem_filter] at hd ⊢
      exact ⟨neg_mem_pop hK hd.1, by omega⟩
    · intro d hd
      simp only [hPn, hPp, mem_filter] at hd ⊢
      exact ⟨neg_mem_pop hK hd.1, by omega⟩
    · intro d _; simp
    · intro d _; simp
  have h0 : #P0 ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [hP0, mem_filter] at ha hb
    rw [ha.2, hb.2]
  -- split `Pp` into the part outside `A` and the part inside `A`
  have hPp_sub : Pp ⊆ Finset.Icc 1 (N : ℤ) := by
    intro d hd
    simp only [hPp, hP, mem_filter] at hd
    have hd1 : d ∈ pop A K := hd.1
    rw [pop, mem_filter, mem_image] at hd1
    obtain ⟨⟨⟨a, b⟩, hab, rfl⟩, _⟩ := hd1
    simp only [mem_product] at hab
    have ha := mem_Icc.1 (hA hab.1)
    have hb := mem_Icc.1 (hA hab.2)
    rw [mem_Icc]
    constructor <;> omega
  have hout : #(Pp.filter (· ∉ A)) + #A ≤ N := by
    have : Pp.filter (· ∉ A) ∪ A ⊆ Finset.Icc 1 (N : ℤ) := by
      intro d hd
      rcases mem_union.1 hd with h | h
      · exact hPp_sub (mem_filter.1 h).1
      · exact hA h
    have hdis : Disjoint (Pp.filter (· ∉ A)) A := by
      rw [Finset.disjoint_left]; intro d h1 h2; exact (mem_filter.1 h1).2 h2
    have := card_le_card this
    rw [card_union_of_disjoint hdis] at this
    simpa using this
  have hin : (#(Pp.filter (· ∈ A)) : ℝ) * K ≤ τ := by
    have hsig : ∑ d ∈ Pp.filter (· ∈ A), rep A d ≤ #((A ×ˢ A).filter fun q => q.1 + q.2 ∈ A) := by
      have h1 : ∑ d ∈ Pp.filter (· ∈ A), rep A d =
          #((Pp.filter (· ∈ A)).sigma fun d => (A ×ˢ A).filter fun p => p.1 - p.2 = d) := by
        rw [Finset.card_sigma]; rfl
      rw [h1]
      refine Finset.card_le_card_of_injOn (fun x => (x.2.2, x.1)) ?_ ?_
      · intro x hx
        simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, Set.mem_setOf_eq, mem_product] at hx
        obtain ⟨⟨_, hdA⟩, ⟨ha, hb⟩, hsub⟩ := hx
        simp only [coe_filter, mem_product, Set.mem_setOf_eq]
        refine ⟨⟨hb, hdA⟩, ?_⟩
        have : x.2.2 + x.1 = x.2.1 := by rw [← hsub]; ring
        rw [this]; exact ha
      · intro x hx y hy hxy
        simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, Set.mem_setOf_eq, mem_product] at hx hy
        obtain ⟨⟨_, _⟩, ⟨_, _⟩, hsx⟩ := hx
        obtain ⟨⟨_, _⟩, ⟨_, _⟩, hsy⟩ := hy
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨h1, h2⟩ := hxy
        obtain ⟨d, ⟨a, b⟩⟩ := x
        obtain ⟨d', ⟨a', b'⟩⟩ := y
        simp only at h1 h2 hsx hsy
        subst h1 h2
        have : a = a' := by omega
        subst this
        rfl
    have hge : ∀ d ∈ Pp.filter (· ∈ A), K ≤ (rep A d : ℝ) := by
      intro d hd
      have := (mem_filter.1 (mem_filter.1 hd).1).1
      exact (mem_pop hK).1 this
    calc (#(Pp.filter (· ∈ A)) : ℝ) * K = ∑ d ∈ Pp.filter (· ∈ A), K := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ Pp.filter (· ∈ A), (rep A d : ℝ) := Finset.sum_le_sum hge
      _ ≤ τ := by
          have : ((∑ d ∈ Pp.filter (· ∈ A), rep A d : ℕ) : ℝ) ≤ τ := le_trans (by exact_mod_cast hsig) hτ
          exact_mod_cast this
  have hPp_split : #Pp = #(Pp.filter (· ∉ A)) + #(Pp.filter (· ∈ A)) := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := Pp) (· ∈ A)).symm
  have hin' : (#(Pp.filter (· ∈ A)) : ℝ) ≤ τ / K := by
    rw [le_div_iff₀ hK]; exact hin
  have hout' : (#(Pp.filter (· ∉ A)) : ℝ) + #A ≤ N := by exact_mod_cast hout
  have hsplit' : (#P : ℝ) = #Pp + #Pn + #P0 := by exact_mod_cast hsplit
  have hneg' : (#Pn : ℝ) = #Pp := by exact_mod_cast hneg
  have h0' : (#P0 : ℝ) ≤ 1 := by exact_mod_cast h0
  have hPp' : (#Pp : ℝ) = #(Pp.filter (· ∉ A)) + #(Pp.filter (· ∈ A)) := by exact_mod_cast hPp_split
  have : 2 * τ / K = 2 * (τ / K) := by ring
  rw [this]
  linarith

end lemma8

end TuriMath.CameronErdos.Lemmas.Prop7
