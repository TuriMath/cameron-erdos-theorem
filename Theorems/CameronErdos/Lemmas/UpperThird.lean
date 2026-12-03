import Mathlib
import Theorems.CameronErdos.A
import Theorems.CameronErdos.Lemmas.UpperThirdChain

/-!
# Cameron–Erdős, Lemma 5D: the upper-third count (Euler)

The number of sum-free subsets of `[lo, N]` with `N + 1 ≤ 3 lo` is at most `1000 · (√2)^N`.

Paper proof (issue #19): split `A` into `L = A ∩ [lo, N - lo]` and the top part, so that `A` is
sum-free iff `L + L` avoids the top part; the count is `2^lo · Σ_L 2^{-|(L+L) ∩ [0,N]|}`.  Split `L`
by its minimum `b`: the elements above `N - b` are free, and below that the second-smallest element
`c` gives the chain structure of `Phi` (`UpperThirdChain`), whose bound `(4/3)^{N-2b}` beats `2^{-b}`.
-/

namespace TuriMath.CameronErdos.Lemmas.UpperThird

open Finset Pointwise

/-- The weight of a candidate set of summands. -/
noncomputable def wt (N : ℕ) (L : Finset ℕ) : ℝ := (1 / 2 : ℝ) ^ (((L + L) ∩ Icc 0 N).card)

theorem wt_nonneg (N : ℕ) (L : Finset ℕ) : 0 ≤ wt N L := by unfold wt; positivity

theorem wt_le_one (N : ℕ) (L : Finset ℕ) : wt N L ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem wt_anti (N : ℕ) {L₁ L₂ : Finset ℕ} (h : L₁ ⊆ L₂) : wt N L₂ ≤ wt N L₁ := by
  unfold wt
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  exact card_le_card (inter_subset_inter_right (add_subset_add h h))

/-- Splitting a sum over `powerset (Icc a m)` by the minimum element. -/
theorem sum_powerset_Icc (f : Finset ℕ → ℝ) (m : ℕ) :
    ∀ k a : ℕ, m + 1 - a = k →
      ∑ R ∈ (Icc a m).powerset, f R
        = f ∅ + ∑ c ∈ Icc a m, ∑ R ∈ (Icc (c + 1) m).powerset, f (insert c R) := by
  intro k
  induction k with
  | zero =>
    intro a ha
    have : Icc a m = ∅ := by ext x; simp; omega
    simp [this]
  | succ k ih =>
    intro a ha
    have hle : a ≤ m := by omega
    have hins : insert a (Icc (a + 1) m) = Icc a m := by
      ext x; simp only [mem_insert, mem_Icc]; omega
    have hnot : a ∉ Icc (a + 1) m := by simp
    rw [← hins, sum_powerset_insert hnot, sum_insert hnot, ih (a + 1) (by omega)]
    ring

/-- Elements outside `s` do not matter. -/
theorem sum_powerset_inter (g : Finset ℕ → ℝ) (s t : Finset ℕ) (h : s ⊆ t) :
    ∑ R ∈ t.powerset, g (R ∩ s) = 2 ^ (t \ s).card * ∑ R ∈ s.powerset, g R := by
  have key : ∀ d : Finset ℕ, Disjoint d s →
      ∑ R ∈ (s ∪ d).powerset, g (R ∩ s) = 2 ^ d.card * ∑ R ∈ s.powerset, g R := by
    intro d
    induction d using Finset.induction_on with
    | empty =>
      intro _
      simp only [union_empty, card_empty, pow_zero, one_mul]
      apply sum_congr rfl
      intro R hR
      rw [inter_eq_left.2 (mem_powerset.1 hR)]
    | insert x d hx ih =>
      intro hd
      have hxs : x ∉ s := fun h' => (disjoint_left.1 hd (mem_insert_self _ _)) h'
      have hd' : Disjoint d s := disjoint_of_subset_left (subset_insert _ _) hd
      have hxsd : x ∉ s ∪ d := by simp [hx, hxs]
      rw [union_insert, sum_powerset_insert hxsd, card_insert_of_notMem hx, pow_succ]
      have : ∀ R ∈ (s ∪ d).powerset, g (insert x R ∩ s) = g (R ∩ s) := by
        intro R _
        rw [insert_inter_of_notMem hxs]
      rw [sum_congr rfl this, ih hd']
      ring
  have := key (t \ s) (disjoint_sdiff_self_left)
  rwa [union_sdiff_of_subset h] at this

theorem inner_bound (N b c : ℕ) (hbc : b < c) (hcm : c ≤ N - b) :
    ∑ R ∈ (Icc (c + 1) (N - b)).powerset, wt N (insert b (insert c R))
      ≤ (4 / 3 : ℝ) ^ (N - 2 * b) := by
  set Y := Icc (c + 1) (N - b) with hY
  set c' := c - b with hc'
  have hc'1 : 1 ≤ c' := by omega
  have step : ∀ R ∈ Y.powerset,
      wt N (insert b (insert c R))
        ≤ (1 / 2 : ℝ) ^ (((R ∪ R.image (· + c')) ∩ Y ∪ (∅ : Finset ℕ)).card) := by
    intro R hR
    unfold wt
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    rw [union_empty]
    refine card_le_card_of_injOn (fun z => b + z) ?_ (fun x _ y _ h => by simpa using h)
    intro z hz
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_union, mem_image] at hz
    obtain ⟨hz1, hzY⟩ := hz
    have hzY' := mem_Icc.1 hzY
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_add, mem_Icc, mem_insert]
    refine ⟨?_, by omega, by omega⟩
    rcases hz1 with h | ⟨x, hx, rfl⟩
    · exact ⟨b, Or.inl rfl, z, Or.inr (Or.inr h), rfl⟩
    · exact ⟨c, Or.inr (Or.inl rfl), x, Or.inr (Or.inr hx), by omega⟩
  have hsum : ∑ R ∈ Y.powerset, wt N (insert b (insert c R)) ≤ Phi c' Y ∅ :=
    sum_le_sum step
  have hst : starts c' Y ⊆ Ioc c (c + c') := by
    intro x hx
    simp only [starts, mem_filter, hY, mem_Icc, not_and, mem_Ioc] at hx ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    refine ⟨by omega, ?_⟩
    by_contra hcon
    exact h3 (by omega) (by omega) (by omega)
  have hcs : (starts c' Y).card ≤ c' := by
    have := card_le_card hst
    simpa using this
  have hphi := phi_le c' hc'1 Y ∅ (empty_subset _)
  have hYc : Y.card = N - b - c := by rw [hY, Nat.card_Icc]; omega
  calc _ ≤ Phi c' Y ∅ := hsum
    _ ≤ _ := hphi
    _ ≤ (4 / 3 : ℝ) ^ (N - 2 * b) := by
      simp only [card_empty, pow_zero, mul_one]
      apply pow_le_pow_right₀ (by norm_num)
      omega

theorem per_b (N lo b : ℕ) (hlo : lo ≤ b) (hb2 : 2 * b ≤ N) :
    ∑ R ∈ (Icc (b + 1) (N - lo)).powerset, wt N (insert b R)
      ≤ 2 ^ (b - lo) * (1 + (N - 2 * b : ℕ) * (4 / 3 : ℝ) ^ (N - 2 * b)) := by
  set s := Icc (b + 1) (N - b) with hs
  set t := Icc (b + 1) (N - lo) with ht
  have hst : s ⊆ t := Icc_subset_Icc (le_refl _) (by omega)
  set g : Finset ℕ → ℝ := fun R => wt N (insert b R) with hg
  have h1 : ∑ R ∈ t.powerset, wt N (insert b R) ≤ ∑ R ∈ t.powerset, g (R ∩ s) := by
    apply sum_le_sum
    intro R _
    exact wt_anti N (insert_subset_insert _ inter_subset_left)
  rw [sum_powerset_inter g s t hst] at h1
  have hcard : (t \ s).card = b - lo := by
    rw [card_sdiff_of_subset hst, ht, hs]; simp; omega
  rw [hcard] at h1
  have h2 := sum_powerset_Icc g (N - b) (N - b + 1 - (b + 1)) (b + 1) rfl
  have h3 : ∑ R ∈ s.powerset, g R ≤ 1 + (N - 2 * b : ℕ) * (4 / 3 : ℝ) ^ (N - 2 * b) := by
    rw [hs, h2]
    have hg0 : g ∅ ≤ 1 := wt_le_one _ _
    have hin : ∀ c ∈ Icc (b + 1) (N - b),
        ∑ R ∈ (Icc (c + 1) (N - b)).powerset, g (insert c R) ≤ (4 / 3 : ℝ) ^ (N - 2 * b) := by
      intro c hc
      have hc' := mem_Icc.1 hc
      exact inner_bound N b c (by omega) hc'.2
    have := sum_le_card_nsmul _ _ _ hin
    have hcc : (Icc (b + 1) (N - b)).card = N - 2 * b := by simp; omega
    rw [hcc, nsmul_eq_mul] at this
    linarith
  calc _ ≤ _ := h1
    _ ≤ 2 ^ (b - lo) * (1 + (N - 2 * b : ℕ) * (4 / 3 : ℝ) ^ (N - 2 * b)) := by
      apply mul_le_mul_of_nonneg_left h3 (by positivity)

end TuriMath.CameronErdos.Lemmas.UpperThird
