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

/-- Reduction: the count of sum-free subsets of `[lo, N]` is `2^lo · Σ_L wt N L`. -/
theorem count_le_sum (N lo : ℕ) (h2 : 2 * lo ≤ N) (h3 : N + 1 ≤ 3 * lo) :
    (((Icc lo N).powerset.filter A.SumFree).card : ℝ)
      ≤ 2 ^ lo * ∑ L ∈ (Icc lo (N - lo)).powerset, wt N L := by
  classical
  set F := (Icc lo N).powerset.filter A.SumFree with hF
  set hi := N - lo with hhi
  set W := Ioc hi N with hW
  have hWc : W.card = lo := by rw [hW, Nat.card_Ioc]; omega
  have hmaps : ∀ A ∈ F, A ∩ Icc lo hi ∈ (Icc lo hi).powerset :=
    fun A _ => mem_powerset.2 inter_subset_right
  have hsplit := card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ L ∈ (Icc lo hi).powerset,
      ((F.filter fun A => A ∩ Icc lo hi = L).card : ℝ) ≤ 2 ^ lo * wt N L := by
    intro L hL
    have hLsub := mem_powerset.1 hL
    have hsets : (L + L) ∩ Icc 0 N = W ∩ (L + L) := by
      ext x
      simp only [mem_inter, mem_add, mem_Icc, hW, mem_Ioc]
      constructor
      · rintro ⟨⟨y, hy, z, hz, rfl⟩, _, h⟩
        have h1 := mem_Icc.1 (hLsub hy)
        have h2' := mem_Icc.1 (hLsub hz)
        exact ⟨⟨by omega, h⟩, y, hy, z, hz, rfl⟩
      · rintro ⟨⟨_, h⟩, hx⟩
        exact ⟨hx, by omega, h⟩
    have hinj : (F.filter fun A => A ∩ Icc lo hi = L).card ≤ ((W \ (L + L)).powerset).card := by
      refine card_le_card_of_injOn (fun A => A ∩ W) ?_ ?_
      · intro A hA
        simp only [coe_filter, hF, mem_powerset, Set.mem_ofPred_eq, mem_filter] at hA
        obtain ⟨⟨_, hsf⟩, hAL⟩ := hA
        simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_sdiff]
        intro x hx
        simp only [coe_inter, Set.mem_inter_iff, mem_coe] at hx
        refine ⟨hx.2, fun hxs => ?_⟩
        have hLA : L ⊆ A := by rw [← hAL]; exact inter_subset_left
        have : x ∈ A + A := add_subset_add hLA hLA hxs
        exact (disjoint_left.1 hsf this) hx.1
      · intro A hA A' hA' hAA
        simp only [coe_filter, hF, mem_powerset, Set.mem_ofPred_eq, mem_filter] at hA hA'
        have key : ∀ B B' : Finset ℕ, B ⊆ Icc lo N → B' ⊆ Icc lo N →
            B ∩ Icc lo hi = L → B' ∩ Icc lo hi = L → B ∩ W = B' ∩ W → B ⊆ B' := by
          intro B B' hB hB' hBL hB'L hBB x hx
          have hxN := mem_Icc.1 (hB hx)
          by_cases hxh : x ≤ hi
          · have : x ∈ B ∩ Icc lo hi := mem_inter.2 ⟨hx, mem_Icc.2 ⟨hxN.1, hxh⟩⟩
            rw [hBL, ← hB'L] at this
            exact (mem_inter.1 this).1
          · have : x ∈ B ∩ W := mem_inter.2 ⟨hx, by rw [hW, mem_Ioc]; omega⟩
            rw [hBB] at this
            exact (mem_inter.1 this).1
        exact subset_antisymm (key A A' hA.1.1 hA'.1.1 hA.2 hA'.2 hAA)
          (key A' A hA'.1.1 hA.1.1 hA'.2 hA.2 hAA.symm)
    rw [card_powerset] at hinj
    have hkk := card_sdiff_add_card_inter W (L + L)
    rw [hWc] at hkk
    have hwt : wt N L = (1 / 2 : ℝ) ^ ((W ∩ (L + L)).card) := by
      unfold wt; rw [hsets]
    have hcalc : (2 : ℝ) ^ lo * wt N L = 2 ^ ((W \ (L + L)).card) := by
      rw [hwt, ← hkk, pow_add, mul_assoc, ← mul_pow]
      norm_num
    rw [hcalc]
    exact_mod_cast hinj
  calc _ = ((∑ L ∈ (Icc lo hi).powerset, (F.filter fun A => A ∩ Icc lo hi = L).card : ℕ) : ℝ) := by
        rw [← hsplit]
    _ = ∑ L ∈ (Icc lo hi).powerset, ((F.filter fun A => A ∩ Icc lo hi = L).card : ℝ) := by
        push_cast; rfl
    _ ≤ ∑ L ∈ (Icc lo hi).powerset, 2 ^ lo * wt N L := sum_le_sum hfiber
    _ = _ := by rw [mul_sum]

/-! ### The final summation -/

theorem geom_two_le (n : ℕ) : ∑ i ∈ range n, (2 : ℝ) ^ i ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; linarith

theorem sum_k_xk_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 24 / 25) (n : ℕ) :
    ∑ k ∈ range n, (k : ℝ) * x ^ k ≤ 600 := by
  have hx : ‖x‖ < 1 := by rw [Real.norm_of_nonneg h0]; linarith
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one hx
  have hle := sum_le_hasSum (range n) (fun i _ => by positivity) hs
  refine hle.trans ?_
  have hpos : 0 < (1 - x) ^ 2 := by nlinarith
  rw [div_le_iff₀ hpos]
  nlinarith

theorem sqrt_facts : (1 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 2 ∧ (25 / 18 : ℝ) ≤ Real.sqrt 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num
  · apply Real.le_sqrt_of_sq_le; norm_num

theorem two_pow_le (b N : ℕ) (h : 2 * b ≤ N) : (2 : ℝ) ^ b ≤ Real.sqrt 2 ^ N := by
  obtain ⟨h1, _, _⟩ := sqrt_facts
  have : (2 : ℝ) ^ b = Real.sqrt 2 ^ (2 * b) := by
    rw [pow_mul, Real.sq_sqrt (by norm_num)]
  rw [this]
  exact pow_le_pow_right₀ h1 h

theorem total_bound (N lo : ℕ) (h2 : 2 * lo ≤ N) (h3 : N + 1 ≤ 3 * lo) :
    (2 : ℝ) ^ lo * ∑ L ∈ (Icc lo (N - lo)).powerset, wt N L ≤ 1000 * Real.sqrt 2 ^ N := by
  classical
  obtain ⟨hs1, hs2, hs3⟩ := sqrt_facts
  set r := Real.sqrt 2 with hr
  set hi := N - lo with hhi
  have hrpos : 0 < r := by linarith
  have hrN : 0 < r ^ N := by positivity
  have hsplit := sum_powerset_Icc (wt N) hi (hi + 1 - lo) lo rfl
  have hw0 : wt N ∅ = 1 := by simp [wt]
  -- per-b bound
  set C : ℕ → ℝ := fun b => if 2 * b ≤ N then 2 ^ b * (1 + ((N - 2 * b : ℕ) : ℝ) * (4 / 3 : ℝ) ^ (N - 2 * b))
      else 2 ^ (N - b) with hC
  have hper : ∀ b ∈ Icc lo hi,
      (2 : ℝ) ^ lo * ∑ R ∈ (Icc (b + 1) hi).powerset, wt N (insert b R) ≤ C b := by
    intro b hb
    have hb' := mem_Icc.1 hb
    by_cases hb2 : 2 * b ≤ N
    · have := per_b N lo b hb'.1 hb2
      rw [hC]; simp only [if_pos hb2]
      calc _ ≤ (2 : ℝ) ^ lo * (2 ^ (b - lo) * (1 + ((N - 2 * b : ℕ) : ℝ) * (4 / 3 : ℝ) ^ (N - 2 * b))) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by rw [← mul_assoc, ← pow_add]; congr 2; omega
    · rw [hC]; simp only [if_neg hb2]
      have hle : ∑ R ∈ (Icc (b + 1) hi).powerset, wt N (insert b R)
          ≤ ∑ R ∈ (Icc (b + 1) hi).powerset, (1 : ℝ) := sum_le_sum (fun R _ => wt_le_one _ _)
      rw [sum_const, card_powerset, nsmul_eq_mul, mul_one] at hle
      have hcc : (Icc (b + 1) hi).card = hi - b := by rw [Nat.card_Icc]; omega
      rw [hcc] at hle
      calc _ ≤ (2 : ℝ) ^ lo * (2 ^ (hi - b) : ℕ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); exact_mod_cast hle
        _ = _ := by push_cast; rw [← pow_add]; congr 1; omega
  have hmain : (2 : ℝ) ^ lo * ∑ L ∈ (Icc lo hi).powerset, wt N L ≤ 2 ^ lo + ∑ b ∈ Icc lo hi, C b := by
    rw [hsplit, hw0, mul_add, mul_one, mul_sum]
    exact add_le_add_right (sum_le_sum hper) _
  -- split the sum of `C`
  set S1 := (Icc lo hi).filter (fun b => 2 * b ≤ N) with hS1
  set S2 := (Icc lo hi).filter (fun b => ¬ (2 * b ≤ N)) with hS2
  have hCsplit : ∑ b ∈ Icc lo hi, C b
      = ∑ b ∈ S1, 2 ^ b * (1 + ((N - 2 * b : ℕ) : ℝ) * (4 / 3 : ℝ) ^ (N - 2 * b))
        + ∑ b ∈ S2, (2 : ℝ) ^ (N - b) := by
    rw [hC, sum_ite]
  set x : ℝ := (4 / 3) / r with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 24 / 25 := by
    rw [hx, div_le_iff₀ hrpos]
    nlinarith
  -- part A1
  have hA1 : ∑ b ∈ S1, (2 : ℝ) ^ b ≤ 2 * r ^ N := by
    have hsub : S1 ⊆ range (N / 2 + 1) := by
      intro b hb
      simp only [hS1, mem_filter] at hb
      simp only [mem_range]; omega
    calc ∑ b ∈ S1, (2 : ℝ) ^ b ≤ ∑ b ∈ range (N / 2 + 1), (2 : ℝ) ^ b :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 ^ (N / 2 + 1) := geom_two_le _
      _ = 2 * 2 ^ (N / 2) := by ring
      _ ≤ 2 * r ^ N := by
          have := two_pow_le (N / 2) N (by omega)
          linarith
  -- part A2
  have hterm : ∀ b ∈ S1, (2 : ℝ) ^ b * (((N - 2 * b : ℕ) : ℝ) * (4 / 3 : ℝ) ^ (N - 2 * b))
      = r ^ N * (((N - 2 * b : ℕ) : ℝ) * x ^ (N - 2 * b)) := by
    intro b hb
    simp only [hS1, mem_filter] at hb
    obtain ⟨k, hk⟩ : ∃ k, N = 2 * b + k := ⟨N - 2 * b, by omega⟩
    have hk' : N - 2 * b = k := by omega
    have hxk : x ^ k = (4 / 3 : ℝ) ^ k / r ^ k := by rw [hx, div_pow]
    rw [hk', hk, pow_add, hxk, show (2 : ℝ) ^ b = r ^ (2 * b) by
      rw [pow_mul, hr, Real.sq_sqrt (by norm_num)]]
    have : r ^ k ≠ 0 := by positivity
    field_simp
  have hA2 : ∑ b ∈ S1, (2 : ℝ) ^ b * (((N - 2 * b : ℕ) : ℝ) * (4 / 3 : ℝ) ^ (N - 2 * b))
      ≤ 600 * r ^ N := by
    rw [sum_congr rfl hterm, ← mul_sum]
    have hinj : Set.InjOn (fun b => N - 2 * b) (S1 : Set ℕ) := by
      intro a ha b hb hab
      simp only [hS1, coe_filter, mem_filter, Set.mem_setOf_eq] at ha hb
      simp only at hab
      omega
    have himg : ∑ b ∈ S1, (((N - 2 * b : ℕ) : ℝ) * x ^ (N - 2 * b))
        = ∑ k ∈ S1.image (fun b => N - 2 * b), ((k : ℝ) * x ^ k) :=
      (sum_image (f := fun k : ℕ => (k : ℝ) * x ^ k) hinj).symm
    have hsub : S1.image (fun b => N - 2 * b) ⊆ range (N + 1) := by
      intro k hk
      simp only [mem_image] at hk
      obtain ⟨b, _, rfl⟩ := hk
      simp only [mem_range]; omega
    have := calc ∑ k ∈ S1.image (fun b => N - 2 * b), ((k : ℝ) * x ^ k)
          ≤ ∑ k ∈ range (N + 1), ((k : ℝ) * x ^ k) :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 600 := sum_k_xk_le hx0 hx1 _
    rw [himg]
    nlinarith
  -- part B
  have hB : ∑ b ∈ S2, (2 : ℝ) ^ (N - b) ≤ 2 * r ^ N := by
    have hinj : Set.InjOn (fun b => N - b) (S2 : Set ℕ) := by
      intro a ha b hb hab
      simp only [hS2, coe_filter, mem_filter, mem_Icc, Set.mem_setOf_eq] at ha hb
      simp only at hab
      omega
    have himg : ∑ b ∈ S2, (2 : ℝ) ^ (N - b) = ∑ j ∈ S2.image (fun b => N - b), (2 : ℝ) ^ j :=
      (sum_image hinj).symm
    have hsub : S2.image (fun b => N - b) ⊆ range ((N + 1) / 2) := by
      intro k hk
      simp only [mem_image] at hk
      obtain ⟨b, hb, rfl⟩ := hk
      simp only [hS2, mem_filter, mem_Icc] at hb
      simp only [mem_range]; omega
    rw [himg]
    calc _ ≤ ∑ j ∈ range ((N + 1) / 2), (2 : ℝ) ^ j :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 ^ ((N + 1) / 2) := geom_two_le _
      _ ≤ r ^ (N + 1) := two_pow_le _ _ (by omega)
      _ = r * r ^ N := by ring
      _ ≤ 2 * r ^ N := by nlinarith
  have hA : ∑ b ∈ S1, (2 : ℝ) ^ b * (1 + ((N - 2 * b : ℕ) : ℝ) * (4 / 3 : ℝ) ^ (N - 2 * b))
      ≤ 602 * r ^ N := by
    have : ∀ b ∈ S1, (2 : ℝ) ^ b * (1 + ((N - 2 * b : ℕ) : ℝ) * (4 / 3 : ℝ) ^ (N - 2 * b))
        = (2 : ℝ) ^ b + (2 : ℝ) ^ b * (((N - 2 * b : ℕ) : ℝ) * (4 / 3 : ℝ) ^ (N - 2 * b)) :=
      fun b _ => by ring
    rw [sum_congr rfl this, sum_add_distrib]
    linarith
  have hlo : (2 : ℝ) ^ lo ≤ r ^ N := two_pow_le lo N h2
  calc _ ≤ _ := hmain
    _ ≤ 1000 * r ^ N := by rw [hCsplit]; linarith

/-- **Lemma 5D.**  The number of sum-free subsets of `[lo, N]`, `N + 1 ≤ 3 lo` (in particular
of `{⌈(N+1)/3⌉, …, N}`), is at most `1000 · (√2)^N`. -/
theorem upper_third_count (N lo : ℕ) (h3 : N + 1 ≤ 3 * lo) :
    (((Icc lo N).powerset.filter A.SumFree).card : ℝ) ≤ 1000 * Real.sqrt 2 ^ N := by
  obtain ⟨hs1, hs2, _⟩ := sqrt_facts
  by_cases h2 : 2 * lo ≤ N
  · exact (count_le_sum N lo h2 h3).trans (total_bound N lo h2 h3)
  · have hc : ((Icc lo N).powerset.filter A.SumFree).card ≤ 2 ^ (N + 1 - lo) := by
      refine (card_filter_le _ _).trans ?_
      rw [card_powerset, Nat.card_Icc]
    have h1 : (((Icc lo N).powerset.filter A.SumFree).card : ℝ) ≤ (2 : ℝ) ^ (N + 1 - lo) := by
      exact_mod_cast hc
    have h4 : (2 : ℝ) ^ (N + 1 - lo) ≤ Real.sqrt 2 ^ (N + 1) := by
      have : (2 : ℝ) ^ (N + 1 - lo) = Real.sqrt 2 ^ (2 * (N + 1 - lo)) := by
        rw [pow_mul, Real.sq_sqrt (by norm_num)]
      rw [this]
      exact pow_le_pow_right₀ hs1 (by omega)
    have hpos : 0 < Real.sqrt 2 ^ N := by positivity
    have : Real.sqrt 2 ^ (N + 1) ≤ 2 * Real.sqrt 2 ^ N := by
      rw [pow_succ]; nlinarith
    linarith

end TuriMath.CameronErdos.Lemmas.UpperThird
