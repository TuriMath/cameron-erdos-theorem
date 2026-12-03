import Mathlib
import Theorems.CameronErdos.Lemmas.KneserIndexTwo
import Theorems.CameronErdos.Lemmas.Prop7.Popular
import Theorems.CameronErdos.Lemmas.Prop7.LLS
import Theorems.CameronErdos.Lemmas.Prop7.Project
import Theorems.CameronErdos.Lemmas.Prop7.Small
import Theorems.CameronErdos.Lemmas.Prop7.Endpoints

/-!
# Cameron–Erdős, Lemma 5C (6): Green's Proposition 7 (Euler)

Green, arXiv:math/0304058, Proposition 7 (structure of almost sum-free sets).  We prove an explicit
version.  Let `A ⊆ [1, N]` have at most `μ⁴ N²` additive triples `(x, y, x + y)` and
`|A| ≥ (12/25) N`, where `0 < μ ≤ 1/10000` and `μ N ≥ 1`.  Then either
* (i) `A` lies in an interval of length at most `2N - 3|A| + 40 μ N` up to at most `5 μ N`
  exceptions (here `2N - 3|A| = (1/2 + 3η) N` for `|A| = (1/2 - η) N`), or
* (ii) `A` has at most `42 μ N` even elements.

Green's `ε` is our `μ⁴`.
-/

namespace TuriMath.CameronErdos.Lemmas.Prop7

open Finset Pointwise TuriMath.CameronErdos.Lemmas

theorem prop7 {A : Finset ℤ} {N : ℕ} {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 10000)
    (hN : 1 ≤ μ * N) (hA : A ⊆ Finset.Icc 1 (N : ℤ))
    (htr : (#((A ×ˢ A).filter fun q => q.1 + q.2 ∈ A) : ℝ) ≤ μ ^ 4 * N ^ 2)
    (hcard : (12 / 25 : ℝ) * N ≤ #A) :
    (∃ a b : ℤ, ((b - a : ℤ) : ℝ) ≤ 2 * N - 3 * #A + 40 * μ * N ∧
        (#(A.filter fun x => x ∉ Finset.Icc a b) : ℝ) ≤ 5 * μ * N) ∨
      (#(A.filter fun x => Even x) : ℝ) ≤ 42 * μ * N := by
  classical
  have hN1000 : (10000 : ℝ) ≤ N := by
    by_contra h
    push_neg at h
    nlinarith
  have hμN : μ * N ≤ N / 10000 := by nlinarith
  have hμ2 : μ ^ 2 * N ≤ μ * N / 10000 := by nlinarith
  have hcard4 : 4 * μ * N < #A := by nlinarith
  obtain ⟨m, M, hmA, hMA, hOut, hBcard⟩ := endpoints hμ (by linarith) hA hcard4
  set K1 : ℝ := 32 * μ ^ 2 * N with hK1
  set Bs := A.filter (fun a => m < a ∧ a ≤ M ∧ a - m ∈ pop A K1 ∧ a - M ∈ pop A K1) with hBs
  have hK1pos : 0 < K1 := by
    have : 0 < (N : ℝ) := by linarith
    positivity
  have hBlow : (#A : ℝ) - 37 * μ * N ≤ #Bs := by linarith
  have hBsub : Bs ⊆ Finset.Ioc m M := by
    intro b hb
    have := (mem_filter.1 hb).2
    exact mem_Ioc.2 ⟨this.1, this.2.1⟩
  have hBpos : 0 < #Bs := by
    have : (0 : ℝ) < #Bs := by linarith
    exact_mod_cast this
  obtain ⟨b0, hb0⟩ := Finset.card_pos.1 hBpos
  have hmM : m < M := by
    have := mem_Ioc.1 (hBsub hb0); omega
  set t : ℕ := (M - m).toNat with ht
  have htz : (t : ℤ) = M - m := by rw [ht]; omega
  have htpos : 0 < t := by omega
  haveI : NeZero t := ⟨by omega⟩
  have hBt : #Bs ≤ t := by
    have := card_le_card hBsub
    rw [Int.card_Ioc] at this
    omega
  have hMN : M ≤ N := (mem_Icc.1 (hA hMA)).2
  have hm1 : 1 ≤ m := (mem_Icc.1 (hA hmA)).1
  have htN : (t : ℝ) ≤ N := by
    have : t ≤ N := by omega
    exact_mod_cast this
  have h4t : (N : ℤ) < 4 * t := by
    have h1 : (#Bs : ℝ) ≤ t := by exact_mod_cast hBt
    have : (N : ℝ) < 4 * t := by nlinarith
    exact_mod_cast this
  -- injectivity of the projection on `Bs`
  have hinj : ∀ b ∈ Bs, ∀ b' ∈ Bs, ((b : ℤ) : ZMod t) = ((b' : ℤ) : ZMod t) → b = b' := by
    intro b hb b' hb' h
    have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub b b' t).1 h
    have hb1 := mem_Ioc.1 (hBsub hb)
    have hb2 := mem_Ioc.1 (hBsub hb')
    have := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
    omega
  set S := A.image (fun a : ℤ => (a : ZMod t)) with hS
  have hSB : #Bs ≤ #S := by
    have : #Bs = #(Bs.image (fun a : ℤ => (a : ZMod t))) :=
      (Finset.card_image_of_injOn (fun b hb b' hb' h => hinj b hb b' hb' h)).symm
    rw [this]
    exact card_le_card (image_subset_image (filter_subset _ _))
  -- Lemma 11 counting
  set K0 : ℝ := μ ^ 2 * N with hK0
  have hK0pos : 0 < K0 := by
    have : 0 < (N : ℝ) := by linarith
    positivity
  have hK1K0 : K0 ≤ K1 := by rw [hK0, hK1]; nlinarith [mul_nonneg (sq_nonneg μ) (Nat.cast_nonneg (α := ℝ) N)]
  have hmt : m + (t : ℤ) = M := by omega
  have hcount := card_pop_add_le (A := A) (B := Bs) (K0 := K0) (K2 := 8 * μ ^ 2 * N) (m := m) hA h4t
    hK0pos (by rw [hK0]; ring) hinj
    (fun b hb => pop_mono hK0pos hK1K0 (mem_filter.1 hb).2.2.2.1)
    (fun b hb => by rw [hmt]; exact pop_mono hK0pos hK1K0 (mem_filter.1 hb).2.2.2.2)
    (fun b hb => by
      have h := pop_proj (A := A) (N := N) (t := t) hA h4t (K := 8 * μ ^ 2 * N)
        (by positivity) (d := b - m) (by
          have : 4 * (8 * μ ^ 2 * N) = K1 := by rw [hK1]; ring
          rw [this]; exact (mem_filter.1 hb).2.2.2.1)
      simpa using h)
  have h8 := lemma8 (A := A) (N := N) hA (τ := μ ^ 4 * N ^ 2) (K := K0) hK0pos htr
  have h8' : 2 * (μ ^ 4 * (N : ℝ) ^ 2) / K0 = 2 * (μ ^ 2 * N) := by
    rw [hK0]; field_simp
  rw [h8'] at h8
  set Q := pop S (8 * μ ^ 2 * N) with hQ
  have hQle : (#Q : ℝ) ≤ 2 * N - 3 * #A + 40 * μ * N := by
    have h1 : (#Q : ℝ) + #Bs ≤ #(pop A K0) := by exact_mod_cast hcount
    nlinarith

  -- Lemma 10
  have hSge : (#A : ℝ) - 36 * μ * N - 1 ≤ #S := by
    have : (#Bs : ℝ) ≤ #S := by exact_mod_cast hSB
    linarith
  have hP : (#Q : ℝ) ≤ 2 * #S - 16 * μ * N := by
    by_contra h
    push_neg at h
    nlinarith
  have hKU : (8 * μ ^ 2 * N) * (#(Finset.univ : Finset (ZMod t)) : ℝ) ≤ (16 * μ * N) ^ 2 / 32 := by
    rw [Finset.card_univ, ZMod.card]
    calc (8 * μ ^ 2 * N) * (t : ℝ) ≤ (8 * μ ^ 2 * N) * N := by
          gcongr
      _ = (16 * μ * N) ^ 2 / 32 := by ring
  obtain ⟨X, hXS, hXcard, hXpop⟩ := lemma10 (S := S) (U := Finset.univ) (K := 8 * μ ^ 2 * N)
    (c := 16 * μ * N) (by positivity) (by nlinarith) (fun a _ b _ => mem_univ _) hKU hP
  have hXlow : (#A : ℝ) - 41 * μ * N ≤ #X := by linarith
  by_cases h1 : t < 2 * #X
  · left
    have hall : ∀ z : ZMod t, z ∈ Q := fun z => by
      obtain ⟨a, ha, b, hb, rfl⟩ := exists_sub_of_two_card_gt h1 z
      exact hXpop a ha b hb
    have hQt : #Q = t := by
      have : Q = Finset.univ := Finset.eq_univ_of_forall hall
      rw [this, Finset.card_univ, ZMod.card]
    have htR : (t : ℝ) = M - m := by exact_mod_cast htz
    refine ⟨m + 1, M, ?_, ?_⟩
    · have : (#Q : ℝ) = t := by exact_mod_cast hQt
      push_cast
      linarith
    · have hsub : A.filter (fun x => x ∉ Finset.Icc (m + 1) M) ⊆ A.filter (fun a => ¬(m < a ∧ a ≤ M)) := by
        intro a ha
        obtain ⟨haA, hna⟩ := mem_filter.1 ha
        refine mem_filter.2 ⟨haA, ?_⟩
        rintro ⟨h1, h2⟩
        exact hna (mem_Icc.2 ⟨by omega, h2⟩)
      have : (#(A.filter fun x => x ∉ Finset.Icc (m + 1) M) : ℝ) ≤ #(A.filter fun a => ¬(m < a ∧ a ≤ M)) := by
        exact_mod_cast card_le_card hsub
      linarith
  · push_neg at h1
    obtain ⟨X', hX'X, hX'c, hX'2⟩ := exists_subset_two_card_lt h1
    have hX'low : (#A : ℝ) - 42 * μ * N ≤ #X' := by
      have : (#X : ℝ) ≤ #X' + 1 := by exact_mod_cast hX'c
      linarith
    have hX'ne : X'.Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < #X' := by linarith
      exact_mod_cast this
    have hX'S : X' ⊆ S := hX'X.trans hXS
    by_cases h3 : 3 * #(X' - X') + t < 6 * #X'
    · -- Case 3: Kneser
      obtain ⟨h2, r, hr⟩ := kneser_parity X' hX'ne hX'2 h3
      set A' := A.filter (fun a => ((a : ℤ) : ZMod t) ∈ X') with hA'
      have hA'card : #X' ≤ #A' := by
        have : X' ⊆ A'.image (fun a : ℤ => (a : ZMod t)) := by
          intro x hx
          obtain ⟨a, ha, rfl⟩ := mem_image.1 (hX'S hx)
          exact mem_image.2 ⟨a, mem_filter.2 ⟨ha, hx⟩, rfl⟩
        exact (card_le_card this).trans card_image_le
      have hpar : ∀ a ∈ A', ((a : ℤ) : ZMod 2) = r := by
        intro a ha
        have := hr _ (mem_filter.1 ha).2
        rw [map_intCast] at this
        exact this
      have hr01 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
      have hA'A : A' ⊆ A := filter_subset _ _
      have hA'low : (#A : ℝ) - 42 * μ * N ≤ #A' := by
        have : (#X' : ℝ) ≤ #A' := by exact_mod_cast hA'card
        linarith
      rcases hr01 r with rfl | rfl
      · exfalso
        have hev : ∀ a ∈ A', Even a := by
          intro a ha
          have := hpar a ha
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
          exact even_iff_two_dvd.2 (by exact_mod_cast this)
        have hpos : 0 ≤ ((N : ℝ) / 4 - 1) - 3 * ((N : ℝ) / 2 - #A') := by linarith
        have := triples_even (A := A') (fun a ha => hA (hA'A ha)) hev hpos
        have htr' : (#((A' ×ˢ A').filter fun q => q.1 + q.2 ∈ A') : ℝ) ≤ μ ^ 4 * N ^ 2 := by
          refine le_trans ?_ htr
          exact_mod_cast card_le_card (by
            intro q hq
            simp only [mem_filter, mem_product] at hq ⊢
            exact ⟨⟨hA'A hq.1.1, hA'A hq.1.2⟩, hA'A hq.2⟩)
        have hμ4 : μ ^ 4 ≤ μ := pow_le_of_le_one hμ.le (by linarith) (by norm_num)
        have hP1 : (N : ℝ) / 5 ≤ (N : ℝ) / 4 - 1 := by linarith
        have hP2 : (N : ℝ) / 10 ≤ ((N : ℝ) / 4 - 1) - 3 * ((N : ℝ) / 2 - #A') := by linarith
        have hprod := mul_le_mul hP1 hP2 (by positivity) (by linarith)
        have hμ4' : μ ^ 4 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 / 10000 := by
          have : μ ^ 4 ≤ 1 / 10000 := hμ4.trans hμ1
          have h0 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
          calc μ ^ 4 * (N : ℝ) ^ 2 ≤ (1 / 10000) * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right this h0
            _ = (N : ℝ) ^ 2 / 10000 := by ring
        have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
        linarith
      · right
        have hdisj : Disjoint (A.filter fun x => Even x) A' := by
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          have h1 := (mem_filter.1 ha1).2
          have h2 := hpar a ha2
          have : (2 : ℤ) ∣ a := even_iff_two_dvd.1 h1
          have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).2 (by exact_mod_cast this)
          rw [h3] at h2
          exact absurd h2 (by decide)
        have hsub : (A.filter fun x => Even x) ∪ A' ⊆ A := union_subset (filter_subset _ _) hA'A
        have := card_le_card hsub
        rw [card_union_of_disjoint hdisj] at this
        have : (#(A.filter fun x => Even x) : ℝ) + #A' ≤ #A := by exact_mod_cast this
        linarith
    · -- Case 2: impossible
      exfalso
      have hsub : X' - X' ⊆ Q := by
        intro z hz
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.1 hz
        exact hXpop a (hX'X ha) b (hX'X hb)
      have h4 : 6 * #X' ≤ 3 * #Q + t := by
        have := card_le_card hsub
        omega
      have h5 : (6 : ℝ) * #X' ≤ 3 * #Q + t := by exact_mod_cast h4
      linarith

end TuriMath.CameronErdos.Lemmas.Prop7

namespace TuriMath.CameronErdos.Lemmas.Prop7

open Finset

/-- **Proposition 7 for subsets of `ℕ`.**  `triples A` is the count `#{(x, y) ∈ A × A : x + y ∈ A}`
(`Lemmas.triples` of `GranularFamily`). -/
theorem prop7_nat {A : Finset ℕ} {N : ℕ} {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 10000)
    (hN : 1 ≤ μ * N) (hA : A ⊆ Finset.Icc 1 N)
    (htr : (#((A ×ˢ A).filter fun q => q.1 + q.2 ∈ A) : ℝ) ≤ μ ^ 4 * N ^ 2)
    (hcard : (12 / 25 : ℝ) * N ≤ #A) :
    (∃ a b : ℤ, ((b - a : ℤ) : ℝ) ≤ 2 * N - 3 * #A + 40 * μ * N ∧
        (#(A.filter fun x : ℕ => (x : ℤ) ∉ Finset.Icc a b) : ℝ) ≤ 5 * μ * N) ∨
      (#(A.filter fun x : ℕ => Even x) : ℝ) ≤ 42 * μ * N := by
  classical
  set B : Finset ℤ := A.image (fun n : ℕ => (n : ℤ)) with hB
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := Nat.cast_injective
  have hBc : #B = #A := card_image_of_injective _ hinj
  have hBA : B ⊆ Finset.Icc 1 (N : ℤ) := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hz
    have := mem_Icc.1 (hA hn)
    exact mem_Icc.2 ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have htr' : (#((B ×ˢ B).filter fun q => q.1 + q.2 ∈ B) : ℝ) ≤ μ ^ 4 * N ^ 2 := by
    refine le_trans ?_ htr
    have : #((B ×ˢ B).filter fun q => q.1 + q.2 ∈ B) ≤ #((A ×ˢ A).filter fun q => q.1 + q.2 ∈ A) := by
      refine Finset.card_le_card_of_injOn (fun q : ℤ × ℤ => (q.1.toNat, q.2.toNat)) ?_ ?_
      · rintro ⟨q1, q2⟩ hq
        simp only [coe_filter, mem_product, Set.mem_setOf_eq, hB, mem_image] at hq ⊢
        obtain ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, ⟨c, hc, h3⟩⟩ := hq
        have h4 : (c : ℤ) = a + b := h3
        have : c = a + b := by exact_mod_cast h4
        simp only [Int.toNat_natCast]
        exact ⟨⟨ha, hb⟩, this ▸ hc⟩
      · rintro ⟨q1, q2⟩ hq ⟨p1, p2⟩ hp h
        simp only [coe_filter, mem_product, Set.mem_setOf_eq, hB, mem_image] at hq hp
        obtain ⟨⟨⟨a, _, rfl⟩, ⟨b, _, rfl⟩⟩, _⟩ := hq
        obtain ⟨⟨⟨a', _, rfl⟩, ⟨b', _, rfl⟩⟩, _⟩ := hp
        simp only [Prod.mk.injEq, Int.toNat_natCast] at h
        simp [h]
    exact_mod_cast this
  have hcardB : (12 / 25 : ℝ) * N ≤ #B := by rw [hBc]; exact hcard
  rcases prop7 hμ hμ1 hN hBA htr' hcardB with ⟨a, b, h1, h2⟩ | h
  · left
    refine ⟨a, b, by rw [hBc] at h1; exact h1, ?_⟩
    have : #(B.filter fun x => x ∉ Finset.Icc a b) = #(A.filter fun x : ℕ => (x : ℤ) ∉ Finset.Icc a b) := by
      rw [hB, Finset.filter_image, card_image_of_injective _ hinj]
    rw [this] at h2; exact h2
  · right
    have : #(B.filter fun x => Even x) = #(A.filter fun x : ℕ => Even x) := by
      rw [hB, Finset.filter_image, card_image_of_injective _ hinj]
      congr 2
      ext n; simp
    rw [this] at h; exact h

end TuriMath.CameronErdos.Lemmas.Prop7
