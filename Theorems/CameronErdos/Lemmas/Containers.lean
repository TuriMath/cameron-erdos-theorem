import Mathlib
import Theorems.CameronErdos.Lemmas.GranularAsymptotics

/-!
# Cameron–Erdős, Lemma 4: granularization and the container family (Euler)

Green, arXiv:math/0304058, §3 (Propositions 3–6; the issue calls it "§4").

**Main result** `container_family`.  For every `η > 0` and `γ > 0` there is `N₀` such that for every
`N ≥ N₀` there is a family `F` of subsets of `[N] = {1, …, N}` with

* `|F| ≤ 2^{γ N}`   (so `2^{o(N)}`; compare with the slack `2^{(1/2 - c)N}` of the sets counted
  with exponential slack),
* every `B ∈ F` has at most `η N²` additive triples `(x, y, x + y)`, `x, y, x + y ∈ B`,
* every sum-free `A ⊆ [N]` is contained in some `B ∈ F`.

This is Green's Proposition 6 (`F` is `2^{o(N)}`, members have `o(N²)` additive triples, every
sum-free set is contained in a member), with the parameters in the quantified form that §5 (the
structure of almost sum-free sets, Proposition 7 / Corollary 13) consumes: only the family `F`
loses (a `2^{γN}` factor); no individual set is lossy, as in the two-part form of #3 and #7.

Proof outline (all of it is in `GranularFourier`, `GranularCells`, `GranularSets`,
`GranularDilate`, `GranularContainers`, `GranularFamily`, `GranularAsymptotics`): reduce to `Z/pZ`
(`Reduction`), take a good length `d` (`LargeSpectrum`), dilate it to `1`, cut `Z/pZ` into `M` cells
of length `D` or `D+1`, put `T` = cells where `A` has density `≥ ε`, `G(T)` = their union, `E = A ∖ G(T)`
(`|E| ≤ εp`); `G(T)` has `≤ η p²` additive triples (Fourier: `GranularFourier`; combinatorial:
`GranularSets`); count the choices `(d, T, E)`.
-/

namespace TuriMath.CameronErdos.Lemmas

open Finset

/-- **Container family** (Green's Proposition 6, quantified form). -/
theorem container_family {η γ : ℝ} (hη : 0 < η) (hγ : 0 < γ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ F : Finset (Finset ℕ),
      (F.card : ℝ) ≤ (2 : ℝ) ^ (γ * N) ∧
      (∀ B ∈ F, B ⊆ Finset.Icc 1 N ∧ (triples B : ℝ) ≤ η * (N : ℝ) ^ 2) ∧
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → TuriMath.CameronErdos.A.SumFree A → ∃ B ∈ F, A ⊆ B := by
  classical
  set η' : ℝ := min (η / 32) 1 with hη'
  set ε : ℝ := min (min (η / 96) ((γ / 100) ^ 2)) (1 / 2) with hε
  have hη'0 : 0 < η' := lt_min (by positivity) one_pos
  have hη'1 : η' ≤ 1 := min_le_right _ _
  have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hεη : ε ≤ η / 96 := (min_le_left _ _).trans (min_le_left _ _)
  have hεγ : ε ≤ (γ / 100) ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  set D : ℕ := ⌈max (8 / ε) (16 / γ)⌉₊ with hD
  have hD8 : 8 / ε ≤ D := (le_max_left _ _).trans (Nat.le_ceil _)
  have hD16 : 16 / γ ≤ D := (le_max_right _ _).trans (Nat.le_ceil _)
  have hDpos : 0 < D := by
    have : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD8
    exact_mod_cast this
  have hεD : 8 ≤ ε * D := by
    have := mul_le_mul_of_nonneg_left hD8 hε0.le
    rwa [mul_div_cancel₀ _ hε0.ne'] at this
  set δ : ℝ := η' ^ 2 * ε ^ 4 / 20000 with hδ
  set C : ℝ := (16 * ((D : ℝ) + 1) / Real.sqrt δ) ^ ⌊1 / δ ^ 2⌋₊ with hC
  obtain ⟨N₁, hN₁⟩ := exists_lin_le_two_pow (c := γ / 4) (by positivity)
  refine ⟨max (max N₁ (⌈C⌉₊ + 1)) (D ^ 2 + 1), fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNC : ⌈C⌉₊ + 1 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hND : D ^ 2 + 1 ≤ N := (le_max_right _ _).trans hN
  have hN0 : N ≠ 0 := by omega
  obtain ⟨p, hpp, hp1, hp2⟩ := exists_prime_lt_le hN0
  haveI : Fact p.Prime := ⟨hpp⟩
  haveI : NeZero p := ⟨hpp.ne_zero⟩
  set M : ℕ := p / D with hM
  have hpD : D ^ 2 ≤ p := by omega
  have hMD : D ≤ M := by
    rw [hM]; apply (Nat.le_div_iff_mul_le hDpos).2; nlinarith
  have hM0 : 0 < M := lt_of_lt_of_le hDpos hMD
  have hD1 : D * M ≤ p := Nat.mul_div_le p D
  have hD2 : p < (D + 1) * M := by
    have := Nat.div_add_mod p D
    have := Nat.mod_lt p hDpos
    nlinarith
  have hbig : C < p := by
    have : (⌈C⌉₊ : ℝ) < p := by exact_mod_cast (by omega : ⌈C⌉₊ < p)
    exact lt_of_le_of_lt (Nat.le_ceil C) this
  obtain ⟨F, hFc, hFt, hFcov⟩ := container_zmod hM0 hD1 hD2 hε0 hε1 hη'0 hη'1 hεD
    (by omega) hbig
  obtain ⟨F', hF'c, hF'p, hF'cov⟩ := container_nat hp1 F hFt hFcov
  refine ⟨F', ?_, fun B hB => ?_, hF'cov⟩
  · -- cardinality
    have hNr : (0 : ℝ) ≤ N := by positivity
    have hpr : (p : ℝ) ≤ 4 * N := by exact_mod_cast hp2
    have a1 : (p : ℝ) ≤ (2 : ℝ) ^ (γ / 4 * N) := hpr.trans (hN₁ N hN1)
    have a2 : ((2 : ℝ) ^ M) ≤ (2 : ℝ) ^ (γ / 4 * N) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hDr : (16 : ℝ) / γ ≤ D := hD16
      have h1 : (D : ℝ) * M ≤ p := by exact_mod_cast hD1
      have hDpr : (0 : ℝ) < D := by exact_mod_cast hDpos
      have : (M : ℝ) * (16 / γ) ≤ M * D := mul_le_mul_of_nonneg_left hDr (by positivity)
      have h3 : (M : ℝ) * 16 ≤ γ * (M * D) := by
        rw [mul_div_assoc'] at this
        rw [div_le_iff₀ hγ] at this
        linarith
      nlinarith
    have a3 := egen_le_two_pow (N := N) (p := p) hγ hε0 hε1 hεγ hp2
    have a4 : ((F'.card : ℕ) : ℝ) ≤ (p : ℝ) * ((2 : ℝ) ^ M * (egen p ⌊ε * p⌋₊).card) := by
      exact_mod_cast hF'c.trans hFc
    calc (F'.card : ℝ) ≤ (p : ℝ) * ((2 : ℝ) ^ M * (egen p ⌊ε * p⌋₊).card) := a4
      _ ≤ (2 : ℝ) ^ (γ / 4 * N) * ((2 : ℝ) ^ (γ / 4 * N) * (2 : ℝ) ^ (γ / 4 * N)) := by
          gcongr
      _ = (2 : ℝ) ^ (3 * (γ / 4 * N)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
      _ ≤ (2 : ℝ) ^ (γ * N) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : 0 ≤ γ * N := by positivity
          linarith
  · obtain ⟨hB1, hB2⟩ := hF'p B hB
    refine ⟨hB1, hB2.trans ?_⟩
    have hpr : (p : ℝ) ≤ 4 * N := by exact_mod_cast hp2
    have hp0 : (0 : ℝ) ≤ p := by positivity
    have h1 : (p : ℝ) ^ 2 ≤ 16 * (N : ℝ) ^ 2 := by nlinarith
    have h2 : η' ≤ η / 32 := min_le_left _ _
    have h3 : η' + 3 * ε ≤ η / 16 := by linarith
    calc (η' + 3 * ε) * (p : ℝ) ^ 2 ≤ (η / 16) * (16 * (N : ℝ) ^ 2) := by
          apply mul_le_mul h3 h1 (by positivity) (by positivity)
      _ = η * (N : ℝ) ^ 2 := by ring

end TuriMath.CameronErdos.Lemmas
