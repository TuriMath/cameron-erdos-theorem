import Mathlib
import Theorems.CameronErdos.A
import Theorems.CameronErdos.Lemmas.PairGeneral
import Theorems.CameronErdos.Lemmas.OddPairs

/-!
# Cameron–Erdős, Lemma 5E (part 3): the two counting estimates inside a container (Euler)

For a container `B ⊆ [N]`:

* `count_interval`: sum-free `A ⊆ B` containing a fixed `m` and lying in `B` apart from an interval
  `[L, U]`: at most `2^{|B ∖ [L,U]|} · 3^k 2^{U+1-L-... }` with `2k ≥ (U + 1 - L) - m`.
* `count_even_class`: sum-free `A ⊆ B` with an even element: pair with the even `t`, odd part
  avoids `≈ N/8` pairs.
-/

namespace TuriMath.CameronErdos.Lemmas

open Finset

/-- `cnt · 4^k ≤ 3^k · 2^s` gives `cnt ≤ 2^(s - 2k/5)`. -/
theorem real_pair_bound {cnt k s : ℕ} (h : cnt * 4 ^ k ≤ 3 ^ k * 2 ^ s) :
    (cnt : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) - 2 / 5 * k) := by
  have h1 : (cnt : ℝ) * 4 ^ k ≤ 3 ^ k * 2 ^ s := by exact_mod_cast h
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have h2 : (cnt : ℝ) ≤ (3 / 4 : ℝ) ^ k * 2 ^ s := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ h4]; exact h1
  have h3 : (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(2 / 5 : ℝ)) := by
    have e : ((2 : ℝ) ^ ((2 : ℝ) / 5)) ^ 5 = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hp : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 5) := by positivity
    have hle : (2 : ℝ) ^ ((2 : ℝ) / 5) ≤ 4 / 3 := by
      refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
      rw [e]; norm_num
    rw [Real.rpow_neg (by norm_num), le_inv_comm₀ (by norm_num) hp]
    simpa using hle
  have h5 : (3 / 4 : ℝ) ^ k ≤ ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ k := pow_le_pow_left₀ (by norm_num) h3 k
  have h6 : ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ k = (2 : ℝ) ^ (-(2 / 5 : ℝ) * k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  calc (cnt : ℝ) ≤ (3 / 4 : ℝ) ^ k * 2 ^ s := h2
    _ ≤ (2 : ℝ) ^ (-(2 / 5 : ℝ) * k) * (2 : ℝ) ^ (s : ℝ) := by
        rw [Real.rpow_natCast, ← h6]; gcongr
    _ = (2 : ℝ) ^ ((s : ℝ) - 2 / 5 * k) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-- Sum-free `A ⊆ B` containing `m`, counted by the part outside an interval `[L, U]` (free) and the
part inside (pairs `{x, x + m}` avoided). -/
theorem count_interval (B : Finset ℕ) (L U m : ℕ) (hL : 1 ≤ L) (hm : 0 < m) :
    ∃ k : ℕ, U + 1 ≤ L + m + 2 * k ∧
      (B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧ m ∈ A).card * 4 ^ k
        ≤ 3 ^ k * 2 ^ ((B \ Icc L U).card + (U + 1 - L)) := by
  classical
  set D : Finset ℕ := Icc L (U - m) with hD
  obtain ⟨I, hID, hIc, hIdisj⟩ := exists_half_matching m L hm D
    (fun x hx => (mem_Icc.1 hx).1)
    (fun x hx hx1 => by
      have := mem_Icc.1 hx
      exact mem_Icc.2 ⟨by omega, by omega⟩)
  have hDc : D.card = U - m + 1 - L := by rw [hD, Nat.card_Icc]
  refine ⟨I.card, by omega, ?_⟩
  set P : Finset ℕ → Prop := fun A => ∀ x ∈ I, ¬ (x ∈ A ∧ x + m ∈ A) with hP
  have h1 : (B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧ m ∈ A).card
      ≤ (B.powerset.filter P).card := by
    refine card_le_card ?_
    intro A hA
    simp only [mem_filter, mem_powerset] at hA ⊢
    refine ⟨hA.1, fun x _ hx => ?_⟩
    exact Finset.disjoint_left.1 hA.2.1 (Finset.add_mem_add hx.1 hA.2.2) hx.2
  have h2 := card_filter_powerset_le_split B (Icc L U) P
    (fun A C hCA hA x hx hxC => hA x hx ⟨hCA hxC.1, hCA hxC.2⟩)
  have h3 := card_pairFree_f_mul_le (fun x => x + m) I (Icc L U)
    (fun x hx => by
      have := mem_Icc.1 (hID hx)
      exact ⟨mem_Icc.2 ⟨this.1, by omega⟩, mem_Icc.2 ⟨by omega, by omega⟩⟩)
    hIdisj (fun x _ y _ h => by simpa using h)
  rw [Nat.card_Icc] at h3
  calc _ ≤ (B.powerset.filter P).card * 4 ^ I.card := Nat.mul_le_mul_right _ h1
    _ ≤ (2 ^ (B \ Icc L U).card * ((Icc L U).powerset.filter P).card) * 4 ^ I.card :=
        Nat.mul_le_mul_right _ h2
    _ = 2 ^ (B \ Icc L U).card * (((Icc L U).powerset.filter P).card * 4 ^ I.card) := by ring
    _ ≤ 2 ^ (B \ Icc L U).card * (3 ^ I.card * 2 ^ (U + 1 - L)) := Nat.mul_le_mul_left _ h3
    _ = _ := by rw [pow_add]; ring

/-- Sum-free subsets of `B ⊆ [N]` containing an even element: at most
`|B_even| · 2^{|B_even|} · 2^{(N+1)/2 - 2/5 · ((N-5)/8)}`. -/
theorem count_even_class (N : ℕ) (B : Finset ℕ) (hB : B ⊆ Icc 1 N) :
    (((B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧ ∃ x ∈ A, Even x).card : ℕ) : ℝ)
      ≤ (B.filter Even).card * (2 : ℝ) ^ ((B.filter Even).card : ℝ) *
        (2 : ℝ) ^ ((((N + 1) / 2 : ℕ) : ℝ) - 2 / 5 * (((N - 5) / 8 : ℕ) : ℝ)) := by
  classical
  have hsub : (B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧ ∃ x ∈ A, Even x)
      ⊆ (B.filter Even).biUnion fun t =>
        B.powerset.filter fun A => NoT t A := by
    intro A hA
    simp only [mem_filter, mem_powerset, mem_biUnion] at hA ⊢
    obtain ⟨hAB, hsf, t, htA, hte⟩ := hA
    exact ⟨t, ⟨hAB htA, hte⟩, hAB, NoT.of_sumFree hsf htA⟩
  have hper : ∀ t ∈ B.filter Even,
      (((B.powerset.filter fun A => NoT t A).card : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ ((B.filter Even).card : ℝ) *
          (2 : ℝ) ^ ((((N + 1) / 2 : ℕ) : ℝ) - 2 / 5 * (((N - 5) / 8 : ℕ) : ℝ)) := by
    intro t ht
    simp only [mem_filter] at ht
    have htN := (mem_Icc.1 (hB ht.1))
    have ht2 : 2 ≤ t := by
      obtain ⟨r, hr⟩ := ht.2; omega
    obtain ⟨j, hj, hcnt⟩ := odd_pair_count N t ht.2 ht2 htN.2
    have hsplit := card_filter_powerset_le_split B (oddSet N) (fun A => NoT t A)
      (fun A C hCA hA => hA.mono hCA)
    have hout : (B \ oddSet N).card ≤ (B.filter Even).card := by
      refine card_le_card ?_
      intro x hx
      simp only [mem_sdiff, mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      by_contra hne
      have hx1 := mem_Icc.1 (hB hx.1)
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 hne
      exact hx.2 (mem_oddSet.2 ⟨r, by omega, by omega⟩)
    have hr := real_pair_bound hcnt
    rw [card_oddSet] at hr
    have hj0 : (((N - 5) / 8 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : (N - 5) / 8 ≤ j)
    have hr2 : ((((oddSet N).powerset.filter fun C => NoT t C).card : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ ((((N + 1) / 2 : ℕ) : ℝ) - 2 / 5 * (((N - 5) / 8 : ℕ) : ℝ)) := by
      refine hr.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      linarith
    have h2 : ((B \ oddSet N).card : ℝ) ≤ (B.filter Even).card := by exact_mod_cast hout
    calc _ ≤ (((2 ^ (B \ oddSet N).card * ((oddSet N).powerset.filter fun C => NoT t C).card : ℕ)) : ℝ) := by
          exact_mod_cast hsplit
      _ = (2 : ℝ) ^ ((B \ oddSet N).card) * ((((oddSet N).powerset.filter fun C => NoT t C).card : ℕ) : ℝ) := by
          push_cast; ring
      _ ≤ (2 : ℝ) ^ ((B.filter Even).card : ℝ) * (2 : ℝ) ^ ((((N + 1) / 2 : ℕ) : ℝ) - 2 / 5 * (((N - 5) / 8 : ℕ) : ℝ)) := by
          have : (2 : ℝ) ^ ((B \ oddSet N).card) ≤ (2 : ℝ) ^ ((B.filter Even).card : ℝ) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
          gcongr
  calc _ ≤ (((B.filter Even).biUnion fun t => B.powerset.filter fun A => NoT t A).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ((∑ t ∈ B.filter Even, (B.powerset.filter fun A => NoT t A).card : ℕ) : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ = ∑ t ∈ B.filter Even, (((B.powerset.filter fun A => NoT t A).card : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _t ∈ B.filter Even, ((2 : ℝ) ^ ((B.filter Even).card : ℝ) *
          (2 : ℝ) ^ ((((N + 1) / 2 : ℕ) : ℝ) - 2 / 5 * (((N - 5) / 8 : ℕ) : ℝ))) := Finset.sum_le_sum hper
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end TuriMath.CameronErdos.Lemmas
