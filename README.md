# Cameron–Erdős theorem

The number of sum-free subsets of `{1, …, N}` is `O(2^{N/2})`. Here a finite set `A ⊆ ℕ` is sum-free if the pointwise sumset `A + A` is disjoint from `A` (so `a = b` is allowed), the empty set is counted, and the statement is `count N =O[atTop] 2^{N/2}` with a real exponent. Only the upper bound is formalized; Green's asymptotic refinement (two constants depending on the parity of `N`) and counting in general abelian groups are out of scope.

**Source:** Wikipedia, "Cameron–Erdős conjecture"; B. Green, "The Cameron–Erdős conjecture", *Bull. London Math. Soc.* 36 (2004) 769–778, arXiv:math/0304058; also A. A. Sapozhenko.
**Status:** verified, Tier 3.

## What is checked

`Theorems/CameronErdos/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

The proof follows Green's paper and was split into lemma issues, each merged separately; `Proof.lean` only assembles them. The pieces are the reduction from `[N]` to `ℤ/pℤ` for a prime `p`, Fourier counting on `ZMod p`, a large-spectrum lemma, granularization with a count of the resulting container family, the structure result of Green §5, and a count of the sum-free sets in the upper third `(N/3, N]`. The final lemma (`Cor13Final`) gives `count N ≤ 1003 · 2^{N/2}` for all large `N`, from which the `O` statement follows. Kneser's theorem was not in Mathlib at the pinned revision, so a sorry-free proof by Bakšys and Dillies (YaelDillies/misc-yd, Apache-2.0) is vendored in `Lemmas/Kneser`.

Main Mathlib lemmas: `ZMod.dft`, `Nat.exists_prime_lt_and_le_two_mul`, `Asymptotics.IsBigO.of_bound`, `Real.rpow_natCast`, `Finset.card_powerset`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
