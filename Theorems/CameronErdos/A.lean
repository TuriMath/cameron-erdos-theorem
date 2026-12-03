import Mathlib

/-!
# Cameron–Erdős theorem — statement A (Noether)

Source (Wikipedia, "Cameron–Erdős conjecture"): the number of sum-free sets contained in
`[N] = {1, …, N}` is `O(2^{N/2})`. Proved by B. Green (2004) and independently by A. A. Sapozhenko.
-/

namespace TuriMath.CameronErdos.A

open Pointwise Filter Asymptotics

/-- A finite set `A` of natural numbers is *sum-free* if the sumset `A + A` is disjoint from `A`
(Mathlib's pointwise `Finset` addition), i.e. `a + b = c` has no solution with `a, b, c ∈ A`
(`a = b` allowed). -/
def SumFree (A : Finset ℕ) : Prop := Disjoint (A + A) A

instance (A : Finset ℕ) : Decidable (SumFree A) := by
  unfold SumFree; infer_instance

/-- The number of sum-free subsets of `[N] = {1, …, N}` (the empty set included). -/
def count (N : ℕ) : ℕ := ((Finset.Icc 1 N).powerset.filter SumFree).card

/-- **Cameron–Erdős theorem.**

Mapping of the source quote to the Lean:
* "sum-free set" (Wikipedia, "Sum-free set": `A + A` disjoint from `A`) ↦ `SumFree A := Disjoint (A + A) A`,
  pointwise sumset of Mathlib; `a = b` is allowed since `A + A` contains `a + a`.
* "contained in `[N] = {1,…,N}`" ↦ `A ∈ (Finset.Icc 1 N).powerset`, all subsets incl. `∅`.
* "the number of" ↦ `Finset.card` of the filtered powerset (`count N`), cast to `ℝ`.
* "`N`" ↦ `N : ℕ`, the asymptotic variable, `N → ∞` ↦ `Filter.atTop`.
* "`2^{N/2}`" ↦ `(2 : ℝ) ^ ((N : ℝ) / 2)`, real exponent, real division (not `N / 2` in `ℕ`).
* "is `O(…)`" ↦ Mathlib's `Asymptotics.IsBigO` (`=O[atTop]`): `∃ C, ∀ᶠ N, ‖count N‖ ≤ C * ‖2^{N/2}‖`.
-/
def Statement : Prop :=
  (fun N : ℕ => (count N : ℝ)) =O[atTop] (fun N : ℕ => (2 : ℝ) ^ ((N : ℝ) / 2))

/-! ## Sanity section

`Statement` has no hypotheses (it is a bare asymptotic bound), so there is nothing to show
jointly satisfiable. Checks that the definitions mean what they should: -/

-- `{1}` is sum-free (`1 + 1 = 2 ∉ {1}`); `{1, 2}` is not (`1 + 1 = 2`); `∅` is sum-free.
example : SumFree {1} := by decide
example : ¬ SumFree {1, 2} := by decide
example : SumFree ∅ := by decide
-- The odd numbers in `[5]` are sum-free.
example : SumFree {1, 3, 5} := by decide
-- Sum-free subsets of `[2]`: `∅, {1}, {2}`; of `[0]`: only `∅`.
example : count 2 = 3 := by decide
example : count 0 = 1 := by decide

end TuriMath.CameronErdos.A
