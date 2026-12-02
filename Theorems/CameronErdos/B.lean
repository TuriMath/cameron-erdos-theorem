import Mathlib

/-!
# Cameron–Erdős theorem — statement B (Gauss, elementary phrasing)

Source (Wikipedia, "Cameron–Erdős conjecture"):
> the number of sum-free sets contained in `[N] = {1,…,N}` is `O(2^{N/2})`.

Sum-free (Wikipedia, "Sum-free set"):
> A is sum-free if the equation `a + b = c` has no solution with `a, b, c ∈ A`.

## Mapping, source → Lean
* "`a + b = c` has no solution with `a,b,c ∈ A`" → `SumFree A : ∀ a ∈ A, ∀ b ∈ A, a + b ∉ A`
  (`a = b` allowed, since `a` and `b` range independently).
* "sum-free sets contained in `[N] = {1,…,N}`" → `sumFreeSets N`, the subsets of `Finset.Icc 1 N`
  that are `SumFree` (the empty set included).
* "the number of" → `count N := (sumFreeSets N).card : ℕ`.
* "`O(2^{N/2})`" (as `N → ∞`) → there are a constant `C` and a threshold `N₀` with
  `count N ≤ C · 2^{N/2}` for all `N ≥ N₀`.
  Elementary phrasing: both sides are nonnegative, so we square to avoid the real power
  `2^{N/2}` (real division `N/2`): `count N ^ 2 ≤ C · 2 ^ N` in `ℕ`.
  This is equivalent: a real `C'` with `count ≤ C' · 2^{N/2}` gives `C = ⌈C'^2⌉`; conversely
  `count² ≤ C · 2^N` gives `count ≤ √C · 2^{N/2}`.
-/

namespace TuriMath.CameronErdos.B

/-- `A` is sum-free: `a + b = c` has no solution with `a, b, c ∈ A` (`a = b` allowed). -/
def SumFree (A : Finset ℕ) : Prop := ∀ a ∈ A, ∀ b ∈ A, a + b ∉ A

instance : DecidablePred SumFree := fun A => by unfold SumFree; infer_instance

/-- The sum-free subsets of `[N] = {1, …, N}`. -/
def sumFreeSets (N : ℕ) : Finset (Finset ℕ) := (Finset.Icc 1 N).powerset.filter SumFree

/-- The number of sum-free subsets of `[N]`. -/
def count (N : ℕ) : ℕ := (sumFreeSets N).card

/-- **Cameron–Erdős.** The number of sum-free subsets of `{1,…,N}` is `O(2^{N/2})`,
stated squared: `count N ^ 2 ≤ C * 2 ^ N` for all large `N`. -/
def Statement : Prop := ∃ C N₀ : ℕ, ∀ N ≥ N₀, count N ^ 2 ≤ C * 2 ^ N

/-! ## Sanity section -/

-- The statement has no hypotheses; check that its pieces mean what they should.

-- N = 0: only the empty set.  N = 1: ∅, {1} (1 + 1 = 2 ∉ {1}).
example : count 0 = 1 := by decide
example : count 1 = 2 := by decide
-- N = 2: ∅, {1}, {2}; {1,2} fails since 1 + 1 = 2.
example : count 2 = 3 := by decide
-- N = 3: ∅, {1}, {2}, {3}, {1,3}, {2,3}; {1,2} and {1,2,3} fail.
example : count 3 = 6 := by decide
-- N = 4: ∅, {1}, {2}, {3}, {4}, {1,3}, {1,4}, {2,3}, {3,4} ({2,4} fails: 2 + 2 = 4).
example : count 4 = 9 := by decide

-- a = b is allowed: {1, 2} is not sum-free because 1 + 1 = 2.
example : ¬ SumFree {1, 2} := by decide
-- The odd numbers in [5] form a sum-free set (odd + odd is even).
example : SumFree {1, 3, 5} := by decide
-- The empty set is counted.
example : (∅ : Finset ℕ) ∈ sumFreeSets 5 := by decide

-- The bound is not vacuous: with C = 5 it holds for N = 3 (36 ≤ 40) but fails with C = 4 (36 > 32).
example : count 3 ^ 2 ≤ 5 * 2 ^ 3 := by decide
example : ¬ count 3 ^ 2 ≤ 4 * 2 ^ 3 := by decide

end TuriMath.CameronErdos.B
