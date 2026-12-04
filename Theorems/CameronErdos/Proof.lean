import Mathlib
import Theorems.CameronErdos.A
import Theorems.CameronErdos.Lemmas.Cor13Final

/-!
# Cameron–Erdős theorem — proof (Euler)

Assembly of the lemma chain (Green, arXiv:math/0304058):
`Reduction` (transfer to ℤ/pℤ) → `LargeSpectrum`/`Granular*` (containers) → `Prop7`, `KneserIndexTwo`
(structure) → `Prop12`, `UpperThird`, `Cor13*` (counting). `Cor13Final.count_le_const_mul` gives
`count N ≤ 1003 · 2^{N/2}` for all large `N`, which is the `IsBigO` bound of `A.Statement`.
-/

namespace TuriMath.CameronErdos

/-- **Cameron–Erdős theorem**: the number of sum-free subsets of `{1,…,N}` is `O(2^{N/2})`. -/
theorem main : A.Statement := Lemmas.cameron_erdos_statement

end TuriMath.CameronErdos
