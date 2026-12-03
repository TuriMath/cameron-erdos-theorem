import Mathlib

/-!
# Cameron–Erdős, Lemma 5C (4): small combinatorial facts (Euler)

* a subset of `ℤ/tℤ` with more than half of the points has `X - X` everything;
* a large set of even numbers in `[1, N]` has many additive triples (Green: "at least `N²/100`").
-/

namespace TuriMath.CameronErdos.Lemmas.Prop7

open Finset

lemma exists_sub_of_two_card_gt {t : ℕ} [NeZero t] {X : Finset (ZMod t)} (h : t < 2 * #X)
    (z : ZMod t) : ∃ a ∈ X, ∃ b ∈ X, a - b = z := by
  classical
  have h1 : #(X.image (fun x => x - z)) = #X := Finset.card_image_of_injective _ (sub_left_injective)
  have h2 := Finset.card_union_add_card_inter X (X.image (fun x => x - z))
  have h3 : #(X ∪ X.image (fun x => x - z)) ≤ t := by
    have := Finset.card_le_univ (X ∪ X.image (fun x => x - z))
    simpa [ZMod.card] using this
  have h4 : (X ∩ X.image (fun x => x - z)).Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨a, ha⟩ := h4
  obtain ⟨hx, hy⟩ := mem_inter.1 ha
  obtain ⟨b, hb, hba⟩ := mem_image.1 hy
  exact ⟨b, hb, a, hx, by rw [← hba]; abel⟩

lemma exists_subset_two_card_lt {t : ℕ} [NeZero t] {X : Finset (ZMod t)} (h : 2 * #X ≤ t) :
    ∃ X' ⊆ X, #X ≤ #X' + 1 ∧ 2 * #X' < t := by
  classical
  by_cases h' : 2 * #X < t
  · exact ⟨X, subset_rfl, by omega, h'⟩
  · have hpos : 0 < #X := by
      have := Nat.pos_of_ne_zero (NeZero.ne t); omega
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
    refine ⟨X.erase x, erase_subset _ _, ?_, ?_⟩
    · rw [card_erase_of_mem hx]; omega
    · rw [card_erase_of_mem hx]; omega

/-- A set of even numbers in `[1, N]` has many additive triples. -/
theorem triples_even {N : ℕ} {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (N : ℤ)) (hev : ∀ a ∈ A, Even a)
    (hpos : 0 ≤ ((N : ℝ) / 4 - 1) - 3 * ((N : ℝ) / 2 - #A)) :
    ((N : ℝ) / 4 - 1) * (((N : ℝ) / 4 - 1) - 3 * ((N : ℝ) / 2 - #A)) ≤
      #((A ×ˢ A).filter fun q => q.1 + q.2 ∈ A) := by
  classical
  set EV := (Finset.Icc 1 (N : ℤ)).filter Even with hEV
  set L := (Finset.Icc 1 (N : ℤ)).filter (fun x : ℤ => Even x ∧ 2 * x ≤ (N : ℤ)) with hL
  have hAEV : A ⊆ EV := fun a ha => mem_filter.2 ⟨hA ha, hev a ha⟩
  have hLEV : L ⊆ EV := fun a ha => by
    have := mem_filter.1 ha
    exact mem_filter.2 ⟨this.1, this.2.1⟩
  -- size of EV
  have hEVcard : (#EV : ℝ) ≤ N / 2 := by
    have : #EV ≤ N / 2 := by
      have h1 : #EV ≤ #(Finset.Icc (1 : ℤ) ((N / 2 : ℕ) : ℤ)) := by
        refine Finset.card_le_card_of_injOn (fun x => x / 2) ?_ ?_
        · intro x hx
          have hx' := mem_filter.1 hx
          have := mem_Icc.1 hx'.1
          obtain ⟨k, hk⟩ := hx'.2
          simp only [coe_Icc, Set.mem_Icc]
          omega
        · intro x hx y hy hxy
          have hx' := (mem_filter.1 hx).2
          have hy' := (mem_filter.1 hy).2
          obtain ⟨k, hk⟩ := hx'
          obtain ⟨l, hl⟩ := hy'
          simp only at hxy
          omega
      have h2 : #(Finset.Icc (1 : ℤ) ((N / 2 : ℕ) : ℤ)) = N / 2 := by rw [Int.card_Icc]; omega
      omega
    calc (#EV : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ N / 2 := Nat.cast_div_le.trans (by norm_num)
  have hLcard : (N : ℝ) / 4 - 1 ≤ #L := by
    have h1 : #(Finset.Icc (1 : ℤ) ((N / 4 : ℕ) : ℤ)) ≤ #L := by
      refine Finset.card_le_card_of_injOn (fun x => 2 * x) ?_ ?_
      · intro x hx
        have := mem_Icc.1 hx
        simp only [coe_filter, hL, mem_Icc, Set.mem_setOf_eq]
        refine ⟨⟨by omega, by omega⟩, ⟨x, by ring⟩, by omega⟩
      · intro x _ y _ h; simpa using h
    have h2 : N < 4 * (N / 4) + 4 := by omega
    have h3 : (N : ℝ) < 4 * ((N / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast h2
    have : ((N / 4 : ℕ) : ℝ) ≤ #L := by
      have h5 : #(Finset.Icc (1 : ℤ) ((N / 4 : ℕ) : ℤ)) = N / 4 := by rw [Int.card_Icc]; omega
      rw [h5] at h1; exact_mod_cast h1
    linarith
  set M0 := EV.filter (· ∉ A) with hM0
  have hM0card : (#M0 : ℝ) ≤ N / 2 - #A := by
    have h1 : #(EV.filter (· ∈ A)) + #M0 = #EV := Finset.card_filter_add_card_filter_not _
    have h2 : EV.filter (· ∈ A) = A := by
      ext x; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hAEV h, h⟩⟩
    rw [h2] at h1
    have : (#A : ℝ) + #M0 = #EV := by exact_mod_cast h1
    linarith
  set T := (L ×ˢ L).filter (fun q => q.1 ∈ A ∧ q.2 ∈ A ∧ q.1 + q.2 ∈ A) with hT
  have hTsub : T ⊆ (A ×ˢ A).filter fun q => q.1 + q.2 ∈ A := by
    intro q hq
    simp only [hT, mem_filter, mem_product] at hq ⊢
    exact ⟨⟨hq.2.1, hq.2.2.1⟩, hq.2.2.2⟩
  have hcov : L ×ˢ L ⊆ T ∪ (M0 ×ˢ L) ∪ (L ×ˢ M0) ∪ (M0 ×ˢ L).image (fun q => (q.2, q.1 - q.2)) := by
    intro q hq
    obtain ⟨x, y⟩ := q
    simp only [mem_product] at hq
    have hx := mem_filter.1 hq.1
    have hy := mem_filter.1 hq.2
    have hx1 := mem_Icc.1 hx.1
    have hy1 := mem_Icc.1 hy.1
    by_cases hxA : x ∈ A
    · by_cases hyA : y ∈ A
      · by_cases hsA : x + y ∈ A
        · simp only [mem_union]; left; left; left
          exact mem_filter.2 ⟨mem_product.2 hq, hxA, hyA, hsA⟩
        · simp only [mem_union]; right
          refine mem_image.2 ⟨(x + y, x), ?_, by simp⟩
          refine mem_product.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩, hsA⟩, hq.1⟩
          obtain ⟨k, hk⟩ := hx.2.1
          obtain ⟨l, hl⟩ := hy.2.1
          exact ⟨k + l, by omega⟩
      · simp only [mem_union]; left; right
        exact mem_product.2 ⟨hq.1, mem_filter.2 ⟨hLEV hq.2, hyA⟩⟩
    · simp only [mem_union]; left; left; right
      exact mem_product.2 ⟨mem_filter.2 ⟨hLEV hq.1, hxA⟩, hq.2⟩
  have hc1 : #L * #L ≤ #T + (#M0 * #L + #L * #M0 + #M0 * #L) := by
    have h0 := card_le_card hcov
    have e1 := card_union_le (T ∪ (M0 ×ˢ L) ∪ (L ×ˢ M0))
      ((M0 ×ˢ L).image (fun q => (q.2, q.1 - q.2)))
    have e2 := card_union_le (T ∪ (M0 ×ˢ L)) (L ×ˢ M0)
    have e3 := card_union_le T (M0 ×ˢ L)
    have e4 := card_image_le (s := M0 ×ˢ L) (f := fun q : ℤ × ℤ => (q.2, q.1 - q.2))
    simp only [card_product] at h0 e1 e2 e3 e4
    omega
  have hT' : (#T : ℝ) ≤ #((A ×ˢ A).filter fun q => q.1 + q.2 ∈ A) := by
    exact_mod_cast card_le_card hTsub
  have hc1' : (#L : ℝ) * #L ≤ #T + (#M0 * #L + #L * #M0 + #M0 * #L) := by exact_mod_cast hc1
  have hM0nn : (0 : ℝ) ≤ #M0 := by positivity
  have hLnn : (0 : ℝ) ≤ #L := by positivity
  nlinarith [mul_le_mul hLcard (show ((N:ℝ)/4 - 1) - 3 * ((N:ℝ)/2 - #A) ≤ #L - 3 * #M0 by linarith)
    hpos hLnn]

end TuriMath.CameronErdos.Lemmas.Prop7
