import Mathlib
import Theorems.CameronErdos.A
import Theorems.CameronErdos.Lemmas.Cor13
import Theorems.CameronErdos.Lemmas.Containers
import Theorems.CameronErdos.Lemmas.UpperThird

/-!
# Cameron–Erdős, Lemma 5E (part 5): the total bound `count N ≤ 1003 · 2^{N/2}` (Euler)

Every sum-free `A ⊆ [N]` is of one of three kinds:
* no even element: `A ⊆` odd numbers, `≤ 2^{(N+1)/2}` of these;
* all elements `> N/3`: `≤ 1000 · 2^{N/2}` (Lemma 5D, `upper_third_count`);
* otherwise `A` has an even element and an element `≤ N/3`; take a container `B ⊇ A`
  (Lemma 4, `|F| ≤ 2^{N/2000}`) and use `per_container` (`≤ (N+1) 2^{0.499 N}` for each `B`).
-/

namespace TuriMath.CameronErdos.Lemmas

open Finset Filter

private theorem sqrt_two_pow (N : ℕ) : Real.sqrt 2 ^ N = (2 : ℝ) ^ ((N : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

/-- Eventually `N + 1 ≤ 2^{N/2000}`. -/
private theorem eventually_succ_le : ∀ᶠ N : ℕ in atTop, (N : ℝ) + 1 ≤ (2 : ℝ) ^ ((N : ℝ) / 2000) := by
  have hr : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 2000) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have hev := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 2000)) ^ N = (2 : ℝ) ^ ((N : ℝ) / 2000) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  rw [hpow, pow_one] at hN
  have hp : (0 : ℝ) < (2 : ℝ) ^ ((N : ℝ) / 2000) := by positivity
  rw [div_lt_iff₀ hp] at hN
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  linarith

/-- **Total bound.** `count N ≤ 1003 · 2^{N/2}` for all large `N`. -/
theorem count_le_const_mul :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (TuriMath.CameronErdos.A.count N : ℝ) ≤ 1003 * (2 : ℝ) ^ ((N : ℝ) / 2) := by
  classical
  obtain ⟨N₁, hN₁⟩ := container_family (η := (1 / 100000 : ℝ) ^ 4) (γ := 1 / 2000)
    (by positivity) (by positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 eventually_succ_le
  refine ⟨max N₁ (max 1000000 N₂), fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : 1000000 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨F, hFc, hFB, hFcov⟩ := hN₁ N hN1
  have hsucc := hN₂ N hN3
  set lo : ℕ := N / 3 + 1 with hlo
  have hsub : (Finset.Icc 1 N).powerset.filter TuriMath.CameronErdos.A.SumFree ⊆
      (oddSet N).powerset ∪ ((Icc lo N).powerset.filter TuriMath.CameronErdos.A.SumFree) ∪
        F.biUnion fun B => B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧
          (∃ x ∈ A, Even x) ∧ ∃ m ∈ A, 3 * m ≤ N := by
    intro A hA
    simp only [mem_filter, mem_powerset] at hA
    simp only [mem_union, mem_powerset, mem_filter, mem_biUnion]
    by_cases hev : ∃ x ∈ A, Even x
    · by_cases hm : ∃ m ∈ A, 3 * m ≤ N
      · obtain ⟨B, hBF, hAB⟩ := hFcov A hA.1 hA.2
        exact Or.inr ⟨B, hBF, hAB, hA.2, hev, hm⟩
      · push Not at hm
        refine Or.inl (Or.inr ⟨fun x hx => ?_, hA.2⟩)
        have := mem_Icc.1 (hA.1 hx)
        exact mem_Icc.2 ⟨by have := hm x hx; omega, this.2⟩
    · push Not at hev
      refine Or.inl (Or.inl fun x hx => ?_)
      have h1 := mem_Icc.1 (hA.1 hx)
      have h2 := hev x hx
      obtain ⟨r, hr⟩ := h2
      exact mem_oddSet.2 ⟨r, by omega, by omega⟩
  have hcount : TuriMath.CameronErdos.A.count N ≤
      (oddSet N).powerset.card + ((Icc lo N).powerset.filter TuriMath.CameronErdos.A.SumFree).card +
        ∑ B ∈ F, (B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧
          (∃ x ∈ A, Even x) ∧ ∃ m ∈ A, 3 * m ≤ N).card := by
    unfold TuriMath.CameronErdos.A.count
    refine (card_le_card hsub).trans ?_
    refine (card_union_le _ _).trans ?_
    exact Nat.add_le_add (card_union_le _ _) card_biUnion_le
  have hc' : (TuriMath.CameronErdos.A.count N : ℝ) ≤
      ((oddSet N).powerset.card : ℝ) + (((Icc lo N).powerset.filter TuriMath.CameronErdos.A.SumFree).card : ℝ) +
        ∑ B ∈ F, ((B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧
          (∃ x ∈ A, Even x) ∧ ∃ m ∈ A, 3 * m ≤ N).card : ℝ) := by
    exact_mod_cast hcount
  have h2N : (0 : ℝ) < (2 : ℝ) ^ ((N : ℝ) / 2) := by positivity
  -- odd part
  have hodd : ((oddSet N).powerset.card : ℝ) ≤ 2 * (2 : ℝ) ^ ((N : ℝ) / 2) := by
    rw [card_powerset, card_oddSet]
    have h1 : (2 : ℝ) ^ ((N + 1) / 2) ≤ (2 : ℝ) ^ (((N : ℝ) + 1) / 2) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (((N + 1) / 2 : ℕ) : ℝ) * 2 ≤ N + 1 := by exact_mod_cast Nat.div_mul_le_self (N + 1) 2
      linarith
    have h2 : (2 : ℝ) ^ (((N : ℝ) + 1) / 2) ≤ 2 * (2 : ℝ) ^ ((N : ℝ) / 2) := by
      have : ((N : ℝ) + 1) / 2 = (N : ℝ) / 2 + 1 / 2 := by ring
      rw [this, Real.rpow_add (by norm_num)]
      have : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
        calc (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      nlinarith
    push_cast
    exact h1.trans h2
  -- upper third
  have hup : (((Icc lo N).powerset.filter TuriMath.CameronErdos.A.SumFree).card : ℝ)
      ≤ 1000 * (2 : ℝ) ^ ((N : ℝ) / 2) := by
    have := UpperThird.upper_third_count N lo (by omega)
    rwa [sqrt_two_pow] at this
  -- containers
  have hcont : ∑ B ∈ F, ((B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧
          (∃ x ∈ A, Even x) ∧ ∃ m ∈ A, 3 * m ≤ N).card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) / 2) := by
    have hB : ∀ B ∈ F, ((B.powerset.filter fun A => TuriMath.CameronErdos.A.SumFree A ∧
          (∃ x ∈ A, Even x) ∧ ∃ m ∈ A, 3 * m ≤ N).card : ℝ)
        ≤ ((N : ℝ) + 1) * (2 : ℝ) ^ ((499 / 1000 : ℝ) * N) := fun B hB =>
      per_container hN2 (hFB B hB).1 (hFB B hB).2
    calc _ ≤ ∑ _B ∈ F, ((N : ℝ) + 1) * (2 : ℝ) ^ ((499 / 1000 : ℝ) * N) := Finset.sum_le_sum hB
      _ = (F.card : ℝ) * (((N : ℝ) + 1) * (2 : ℝ) ^ ((499 / 1000 : ℝ) * N)) := by simp
      _ ≤ (2 : ℝ) ^ ((1 / 2000 : ℝ) * N) * ((2 : ℝ) ^ ((N : ℝ) / 2000) *
            (2 : ℝ) ^ ((499 / 1000 : ℝ) * N)) := by
          gcongr
      _ = (2 : ℝ) ^ ((N : ℝ) / 2) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
  linarith

/-- **The assembly statement.** `count N = O(2^{N/2})` (Statement A). -/
theorem cameron_erdos_statement : TuriMath.CameronErdos.A.Statement := by
  obtain ⟨N₀, h⟩ := count_le_const_mul
  unfold TuriMath.CameronErdos.A.Statement
  refine Asymptotics.IsBigO.of_bound 1003 (eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact h N hN

end TuriMath.CameronErdos.Lemmas
