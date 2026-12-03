import Mathlib

/-!
# Cameron–Erdős, Lemma 4b: the cell grid (Euler)

Green §3 partitions `Z/pZ` into `M` progressions `I_i` (after the dilation by the good length, `d = 1`)
of length `D` or `D+1`.  Here the cell `I_i` is the set of residues whose least non-negative
representative `v` has `bnd i ≤ v < bnd (i+1)`, where `bnd i = ⌈i p / M⌉`.  The facts we need are
the near-additivity `bnd (i+j) ≤ bnd i + bnd j ≤ bnd (i+j) + 1` (which gives the rule
"`x ∈ I_i`, `y ∈ I_j` ⇒ `x + y ∈ I_{i+j}` or `I_{i+j+1}`") and that all cells have length `D` or `D+1`.
-/

namespace TuriMath.CameronErdos.Lemmas

/-- Cell boundaries: `bnd p M i = ⌈i p / M⌉`. -/
def bnd (p M i : ℕ) : ℕ := (i * p + M - 1) / M

section
variable {p M : ℕ}

lemma bnd_mul_ge (hM : 0 < M) (i : ℕ) : i * p ≤ bnd p M i * M := by
  unfold bnd
  have h1 := Nat.div_add_mod (i * p + M - 1) M
  have h2 := Nat.mod_lt (i * p + M - 1) hM
  rw [mul_comm M] at h1
  omega

lemma bnd_mul_lt (hM : 0 < M) (i : ℕ) : bnd p M i * M < i * p + M := by
  unfold bnd
  have h1 := Nat.div_mul_le_self (i * p + M - 1) M
  omega

lemma bnd_le_iff (hM : 0 < M) (i v : ℕ) : bnd p M i ≤ v ↔ i * p ≤ v * M := by
  unfold bnd
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hM, Nat.succ_mul]
  omega

lemma bnd_zero (hM : 0 < M) : bnd p M 0 = 0 := by
  simp [bnd]; omega

lemma bnd_M (hM : 0 < M) : bnd p M M = p := by
  unfold bnd
  rw [mul_comm M p, show p * M + M - 1 = (M - 1) + M * p by rw [mul_comm]; omega,
    Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (by omega)]
  simp

lemma bnd_add_M (hM : 0 < M) (i : ℕ) : bnd p M (i + M) = bnd p M i + p := by
  unfold bnd
  rw [show (i + M) * p + M - 1 = (i * p + M - 1) + M * p by rw [add_mul]; omega,
    Nat.add_mul_div_left _ _ hM]

lemma bnd_mono (hM : 0 < M) {i j : ℕ} (h : i ≤ j) : bnd p M i ≤ bnd p M j := by
  rw [bnd_le_iff hM]
  have := bnd_mul_ge (p := p) hM j
  have := Nat.mul_le_mul_right p h
  omega

lemma bnd_add_le (hM : 0 < M) (i j : ℕ) : bnd p M (i + j) ≤ bnd p M i + bnd p M j := by
  rw [bnd_le_iff hM, add_mul, add_mul]
  have := bnd_mul_ge (p := p) hM i
  have := bnd_mul_ge (p := p) hM j
  omega

lemma bnd_le_add (hM : 0 < M) (i j : ℕ) : bnd p M i + bnd p M j ≤ bnd p M (i + j) + 1 := by
  have h1 := bnd_mul_lt (p := p) hM i
  have h2 := bnd_mul_lt (p := p) hM j
  have h3 := bnd_mul_ge (p := p) hM (i + j)
  by_contra hcon
  push Not at hcon
  have : (bnd p M (i + j) + 2) * M ≤ (bnd p M i + bnd p M j) * M := Nat.mul_le_mul_right _ hcon
  rw [add_mul, add_mul] at this
  rw [add_mul] at h3
  omega

/-- Cell lengths are `D` or `D + 1`. -/
lemma bnd_succ_sub (hM : 0 < M) {D : ℕ} (hD1 : D * M ≤ p) (hD2 : p < (D + 1) * M) (i : ℕ) :
    D ≤ bnd p M (i + 1) - bnd p M i ∧ bnd p M (i + 1) - bnd p M i ≤ D + 1 := by
  have hmono := bnd_mono (p := p) hM (Nat.le_succ i)
  have h1 := bnd_mul_lt (p := p) hM i
  have h2 := bnd_mul_ge (p := p) hM i
  have h3 := bnd_mul_lt (p := p) hM (i + 1)
  have h4 := bnd_mul_ge (p := p) hM (i + 1)
  rw [add_mul] at h3 h4 hD2
  have hm2 : bnd p M i ≤ bnd p M (i + 1) := hmono
  rw [one_mul] at h3 h4 hD2
  constructor
  · by_contra hcon
    push Not at hcon
    have : (bnd p M (i + 1) - bnd p M i + 1) * M ≤ D * M := Nat.mul_le_mul_right _ hcon
    rw [add_mul, Nat.sub_mul] at this
    have := Nat.mul_le_mul_right M hmono
    omega
  · by_contra hcon
    push Not at hcon
    have : (D + 2) * M ≤ (bnd p M (i + 1) - bnd p M i) * M := Nat.mul_le_mul_right _ hcon
    rw [Nat.sub_mul, add_mul] at this
    have := Nat.mul_le_mul_right M hmono
    omega

end

end TuriMath.CameronErdos.Lemmas
