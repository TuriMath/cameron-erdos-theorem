import Mathlib
import Theorems.CameronErdos.Lemmas.Prop7.Popular

/-!
# Cameron–Erdős, Lemma 5C (3): projection mod `t` (Euler)

Green, arXiv:math/0304058, Lemma 11 (Lev–Smeliansky style).  Let `A ⊆ [1, N]` and `N < 4t`, and let
`S = A mod t ⊆ ℤ/tℤ`.  Then popular differences of `A` project to popular differences of `S`
(loss factor 4), and popular differences of `S` lift to popular differences of `A` (loss factor 8).
Together with a set `B ⊆ A` injective mod `t` with `b - m, b - M` popular, `M = m + t`, this gives
`|D(S)| + |B| ≤ |D(A)|`.
-/

namespace TuriMath.CameronErdos.Lemmas.Prop7

open Finset

variable {t : ℕ} [NeZero t] {N : ℕ}

lemma fibre_card_le {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (N : ℤ)) (hN : (N : ℤ) < 4 * t)
    (x : ZMod t) : #(A.filter fun a => ((a : ℤ) : ZMod t) = x) ≤ 4 := by
  have ht : (0 : ℤ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  have h4 : #(Finset.Icc (0 : ℤ) 3) = 4 := by simp
  rw [← h4]
  refine Finset.card_le_card_of_injOn (fun a => a / (t : ℤ)) ?_ ?_
  · intro a ha
    have ha' := mem_Icc.1 (hA (mem_filter.1 ha).1)
    simp only [coe_Icc, Set.mem_Icc]
    refine ⟨Int.ediv_nonneg (by omega) ht.le, ?_⟩
    have : a / (t : ℤ) < 4 := Int.ediv_lt_of_lt_mul ht (by omega)
    omega
  · intro a ha b hb hab
    have h1 : ((a : ℤ) : ZMod t) = ((b : ℤ) : ZMod t) := by
      rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2]
    rw [ZMod.intCast_eq_intCast_iff'] at h1
    have e1 := Int.mul_ediv_add_emod a t
    have e2 := Int.mul_ediv_add_emod b t
    simp only at hab
    rw [hab, h1] at e1
    omega

lemma rep_le_four_mul {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (N : ℤ)) (hN : (N : ℤ) < 4 * t)
    (d : ℤ) : rep A d ≤ 4 * rep (A.image fun a : ℤ => (a : ZMod t)) (d : ZMod t) := by
  classical
  set s := (A ×ˢ A).filter fun p => p.1 - p.2 = d with hs
  have h1 := Finset.card_le_mul_card_image (f := fun p : ℤ × ℤ => (((p.1 : ℤ) : ZMod t), ((p.2 : ℤ) : ZMod t)))
    s 4 (by
      intro y hy
      refine le_trans ?_ (fibre_card_le hA hN y.1)
      refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, mem_filter, hs, mem_product] at hp ⊢
        exact ⟨hp.1.1.1, by rw [← hp.2]⟩
      · intro p hp q hq hpq
        simp only [Finset.mem_coe, mem_filter, hs, mem_product] at hp hq
        simp only at hpq
        have : p.2 = q.2 := by
          have e1 := hp.1.2; have e2 := hq.1.2
          rw [hpq] at e1
          exact sub_right_injective (e1.trans e2.symm)
        exact Prod.ext hpq this)
  refine h1.trans ?_
  gcongr
  unfold rep
  refine Finset.card_le_card ?_
  intro y hy
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
  simp only [hs, mem_filter, mem_product] at hp ⊢
  refine ⟨⟨mem_image_of_mem _ hp.1.1, mem_image_of_mem _ hp.1.2⟩, ?_⟩
  rw [← hp.2]; push_cast; rfl

lemma pop_proj {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (N : ℤ)) (hN : (N : ℤ) < 4 * t) {K : ℝ}
    (hK : 0 < K) {d : ℤ} (hd : d ∈ pop A (4 * K)) :
    (d : ZMod t) ∈ pop (A.image fun a : ℤ => (a : ZMod t)) K := by
  rw [mem_pop (by positivity)] at hd
  rw [mem_pop hK]
  have := rep_le_four_mul hA hN d
  have h2 : (rep A d : ℝ) ≤ 4 * rep (A.image fun a : ℤ => (a : ZMod t)) (d : ZMod t) := by
    exact_mod_cast this
  linarith

lemma pop_lift {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (N : ℤ)) (hN : (N : ℤ) < 4 * t) {K : ℝ}
    (hK : 0 < K) {r : ZMod t} (hr : r ∈ pop (A.image fun a : ℤ => (a : ZMod t)) K) :
    ∃ d : ℤ, (d : ZMod t) = r ∧ d ∈ pop A (K / 8) := by
  classical
  have ht : (0 : ℤ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  by_contra hcon
  push_neg at hcon
  set S := A.image fun a : ℤ => (a : ZMod t) with hS
  have hrep : K ≤ (rep S r : ℝ) := (mem_pop hK).1 hr
  set Pairs := (A ×ˢ A).filter fun p : ℤ × ℤ => ((p.1 : ℤ) : ZMod t) - ((p.2 : ℤ) : ZMod t) = r with hPairs
  have h1 : rep S r ≤ #Pairs := by
    unfold rep
    refine Finset.card_le_card_of_surjOn (fun p : ℤ × ℤ => (((p.1 : ℤ) : ZMod t), ((p.2 : ℤ) : ZMod t))) ?_
    intro y hy
    obtain ⟨y1, y2⟩ := y
    simp only [coe_filter, mem_product, Set.mem_setOf_eq, hS, mem_image] at hy
    obtain ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, h⟩ := hy
    refine ⟨(a, b), ?_, rfl⟩
    simp only [coe_filter, hPairs, mem_product, Set.mem_setOf_eq]
    exact ⟨⟨ha, hb⟩, h⟩
  set L := (Finset.Icc (-(N : ℤ)) N).filter fun d : ℤ => (d : ZMod t) = r with hL
  have hmaps : ∀ p ∈ Pairs, (fun p : ℤ × ℤ => p.1 - p.2) p ∈ L := by
    intro p hp
    simp only [hPairs, mem_filter, mem_product] at hp
    have h1 := mem_Icc.1 (hA hp.1.1)
    have h2 := mem_Icc.1 (hA hp.1.2)
    simp only [hL, mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    push_cast; exact hp.2
  have h2 := Finset.card_eq_sum_card_fiberwise hmaps
  have h3 : ∀ d ∈ L, #(Pairs.filter fun p => p.1 - p.2 = d) = rep A d := by
    intro d hd
    have hdr : (d : ZMod t) = r := (mem_filter.1 hd).2
    unfold rep
    congr 1
    ext p
    simp only [hPairs, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      refine ⟨⟨h, ?_⟩, h'⟩
      rw [← hdr, ← h']; push_cast; rfl
  rw [Finset.sum_congr rfl h3] at h2
  have hLcard : #L ≤ 8 := by
    have : #(Finset.Icc (-4 : ℤ) 3) = 8 := by simp
    rw [← this]
    refine Finset.card_le_card_of_injOn (fun a => a / (t : ℤ)) ?_ ?_
    · intro a ha
      have ha' := mem_Icc.1 (mem_filter.1 ha).1
      simp only [coe_Icc, Set.mem_Icc]
      constructor
      · exact Int.le_ediv_of_mul_le ht (by omega)
      · have : a / (t : ℤ) < 4 := Int.ediv_lt_of_lt_mul ht (by omega)
        omega
    · intro a ha b hb hab
      have h1 : ((a : ℤ) : ZMod t) = ((b : ℤ) : ZMod t) := by
        rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2]
      rw [ZMod.intCast_eq_intCast_iff'] at h1
      have e1 := Int.mul_ediv_add_emod a t
      have e2 := Int.mul_ediv_add_emod b t
      simp only at hab
      rw [hab, h1] at e1
      omega
  have hlt : ∀ d ∈ L, (rep A d : ℝ) < K / 8 := by
    intro d hd
    have := hcon d (mem_filter.1 hd).2
    rw [mem_pop (by positivity)] at this
    exact not_le.1 this
  have hLne : L.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at h2
    simp at h2
    have : (rep S r : ℝ) ≤ 0 := by exact_mod_cast (h2 ▸ h1)
    linarith
  have h4 : (∑ d ∈ L, (rep A d : ℝ)) < ∑ d ∈ L, K / 8 := Finset.sum_lt_sum_of_nonempty hLne hlt
  rw [Finset.sum_const, nsmul_eq_mul] at h4
  have h5 : (#L : ℝ) * (K / 8) ≤ 8 * (K / 8) := by
    gcongr
    exact_mod_cast hLcard
  have h6 : ((∑ d ∈ L, rep A d : ℕ) : ℝ) = ∑ d ∈ L, (rep A d : ℝ) := by push_cast; rfl
  have h7 : (rep S r : ℝ) ≤ ∑ d ∈ L, (rep A d : ℝ) := by
    rw [← h6]; exact_mod_cast h2 ▸ h1
  linarith

/-- The counting step of Green's Lemma 11: `|D(S)| + |B| ≤ |D(A)|`. -/
theorem card_pop_add_le {A B : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (N : ℤ)) (hN : (N : ℤ) < 4 * t)
    {K0 K2 : ℝ} (hK0 : 0 < K0) (hK2 : K2 / 8 = K0) {m : ℤ}
    (hBinj : ∀ b ∈ B, ∀ b' ∈ B, ((b : ℤ) : ZMod t) = ((b' : ℤ) : ZMod t) → b = b')
    (hB1 : ∀ b ∈ B, b - m ∈ pop A K0) (hB2 : ∀ b ∈ B, b - (m + t) ∈ pop A K0)
    (hB3 : ∀ b ∈ B, (((b - m : ℤ)) : ZMod t) ∈ pop (A.image fun a : ℤ => (a : ZMod t)) K2) :
    #(pop (A.image fun a : ℤ => (a : ZMod t)) K2) + #B ≤ #(pop A K0) := by
  classical
  set S := A.image fun a : ℤ => (a : ZMod t) with hS
  set Q := pop S K2 with hQ
  have hK2' : 0 < K2 := by linarith
  have ht1 : (0 : ℤ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  -- lifts
  have hlift : ∀ r ∈ Q, ∃ d : ℤ, (d : ZMod t) = r ∧ d ∈ pop A K0 := by
    intro r hr
    obtain ⟨d, hd1, hd2⟩ := pop_lift hA hN hK2' hr
    exact ⟨d, hd1, hK2 ▸ hd2⟩
  choose! lift hl1 hl2 using hlift
  -- for `r ∈ R`, a chosen `b`
  let g : ZMod t → ℤ := fun r =>
    if h : ∃ b ∈ B, (((b - m : ℤ)) : ZMod t) = r then h.choose - m else lift r
  let h : ℤ → ℤ := fun b => b - (m + t)
  have hg : ∀ r ∈ Q, g r ∈ pop A K0 ∧ ((g r : ℤ) : ZMod t) = r := by
    intro r hr
    by_cases hex : ∃ b ∈ B, (((b - m : ℤ)) : ZMod t) = r
    · have := hex.choose_spec
      simp only [g, dif_pos hex]
      exact ⟨hB1 _ this.1, this.2⟩
    · simp only [g, dif_neg hex]
      exact ⟨hl2 r hr, hl1 r hr⟩
  have hginj : Set.InjOn g Q := by
    intro r hr r' hr' hrr'
    have := (hg r hr).2
    have := (hg r' hr').2
    rw [← (hg r hr).2, ← (hg r' hr').2, hrr']
  have hhinj : Set.InjOn h B := by
    intro b _ b' _ hbb'
    simp only [h] at hbb'
    omega
  have hdisj : Disjoint (Q.image g) (B.image h) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hz1
    obtain ⟨b, hb, hbz⟩ := mem_image.1 hz2
    have hres : ((g r : ℤ) : ZMod t) = (((b - m : ℤ)) : ZMod t) := by
      rw [← hbz]
      simp only [h]
      push_cast
      simp
    by_cases hex : ∃ b ∈ B, (((b - m : ℤ)) : ZMod t) = r
    · have hspec := hex.choose_spec
      have hgr : g r = hex.choose - m := by simp only [g, dif_pos hex]
      have hb' : hex.choose = b := by
        refine hBinj _ hspec.1 _ hb ?_
        rw [hgr] at hres
        push_cast at hres ⊢
        have := sub_left_injective (b := (m : ZMod t)) hres
        exact this
      simp only [h] at hbz
      rw [hgr, hb'] at hbz
      omega
    · apply hex
      refine ⟨b, hb, ?_⟩
      rw [← (hg r hr).2, hres]
  have hcard : #(Q.image g ∪ B.image h) ≤ #(pop A K0) := by
    refine Finset.card_le_card ?_
    intro z hz
    rcases mem_union.1 hz with hz | hz
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 hz
      exact (hg r hr).1
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hz
      exact hB2 b hb
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hginj,
    Finset.card_image_of_injOn hhinj] at hcard
  exact hcard

end TuriMath.CameronErdos.Lemmas.Prop7
