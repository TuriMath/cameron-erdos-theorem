import Mathlib
import Theorems.CameronErdos.Lemmas.GranularCells
import Theorems.CameronErdos.Lemmas.GranularFourier

/-!
# Cameron–Erdős, Lemma 4c: cells, granular sets and the sum rule (Euler)

The cells `I_i ⊆ Z/pZ` (`i < M`) of `GranularCells`, the label map, the granularization `A ↦ G(T)`
of Green §3, and the rule `x ∈ I_i, y ∈ I_j ⇒ x + y ∈ I_{i+j} ∪ I_{i+j+1}` (indices mod `M`).
-/

namespace TuriMath.CameronErdos.Lemmas

open Finset

variable {p : ℕ} [NeZero p]

/-- The cell label of a residue. -/
def lab (p M : ℕ) (y : ZMod p) : ℕ := y.val * M / p

/-- The cell `I_i`. -/
def cell (p M i : ℕ) [NeZero p] : Finset (ZMod p) := by
  classical exact univ.filter fun y => lab p M y = i

lemma mem_cell_iff_lab {M i : ℕ} {y : ZMod p} : y ∈ cell p M i ↔ lab p M y = i := by
  classical simp [cell]

lemma mem_cell {M : ℕ} (hM : 0 < M) {i : ℕ} {y : ZMod p} :
    y ∈ cell p M i ↔ bnd p M i ≤ y.val ∧ y.val < bnd p M (i + 1) := by
  classical
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  rw [mem_cell_iff_lab]
  unfold lab
  rw [← not_le (b := y.val), bnd_le_iff hM, bnd_le_iff hM, Nat.div_eq_iff hp]
  have : (i + 1) * p = i * p + p := by ring
  have h2 : i * p = i * p := rfl
  rw [mul_comm i p, mul_comm (i + 1) p]
  rw [show p * (i + 1) = p * i + p by ring]
  constructor
  · rintro ⟨h1, h2⟩; omega
  · rintro ⟨h1, h2⟩; omega

lemma lab_lt {M : ℕ} (hM : 0 < M) (y : ZMod p) : lab p M y < M := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  unfold lab
  rw [Nat.div_lt_iff_lt_mul hp]
  have := ZMod.val_lt y
  nlinarith

lemma mem_cell_lab {M : ℕ} (y : ZMod p) : y ∈ cell p M (lab p M y) :=
  mem_cell_iff_lab.2 rfl

lemma lab_eq_of_mem_cell {M i : ℕ} {y : ZMod p} (h : y ∈ cell p M i) : lab p M y = i :=
  mem_cell_iff_lab.1 h

lemma disjoint_cell {M i j : ℕ} (h : i ≠ j) : Disjoint (cell p M i) (cell p M j) := by
  classical
  rw [Finset.disjoint_left]
  intro y hi hj
  exact h ((lab_eq_of_mem_cell hi).symm.trans (lab_eq_of_mem_cell hj))

lemma card_cell {M : ℕ} (hM : 0 < M) {i : ℕ} (hi : i < M) :
    (cell p M i).card = bnd p M (i + 1) - bnd p M i := by
  classical
  have hle : bnd p M (i + 1) ≤ p := by
    have := bnd_mono (p := p) hM (show i + 1 ≤ M from hi)
    rwa [bnd_M hM] at this
  rw [← Nat.card_Ico]
  refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_Ico]; exact (mem_cell hM).1 hy
  · intro a _ b _ h; exact ZMod.val_injective p h
  · intro v hv
    rw [Finset.mem_Ico] at hv
    refine ⟨(v : ZMod p), ?_, ?_⟩
    · rw [mem_cell hM, ZMod.val_natCast_of_lt (by omega)]; exact hv
    · exact ZMod.val_natCast_of_lt (by omega)

lemma card_cell_ge {M D : ℕ} (hM : 0 < M) (hD1 : D * M ≤ p) (hD2 : p < (D + 1) * M) {i : ℕ}
    (hi : i < M) : D ≤ (cell p M i).card := by
  rw [card_cell hM hi]; exact (bnd_succ_sub hM hD1 hD2 i).1

lemma card_cell_le {M D : ℕ} (hM : 0 < M) (hD1 : D * M ≤ p) (hD2 : p < (D + 1) * M) {i : ℕ}
    (hi : i < M) : (cell p M i).card ≤ D + 1 := by
  rw [card_cell hM hi]; exact (bnd_succ_sub hM hD1 hD2 i).2


lemma bnd_add_mul {M : ℕ} (hM : 0 < M) (r q : ℕ) :
    bnd p M (r + q * M) = bnd p M r + q * p := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show r + (q + 1) * M = (r + q * M) + M by ring, bnd_add_M hM, ih]; ring

lemma bnd_lt_bnd_succ {M D : ℕ} (hM : 0 < M) (hD0 : 0 < D) (hD1 : D * M ≤ p)
    (hD2 : p < (D + 1) * M) (i : ℕ) : bnd p M i < bnd p M (i + 1) := by
  have := (bnd_succ_sub hM hD1 hD2 i).1
  omega

/-- **Sum rule.** If `x ∈ I_i` and `y ∈ I_j` then `x + y ∈ I_k` with `k ≡ i + j` or `i + j + 1`. -/
lemma lab_add {M D : ℕ} (hM : 0 < M) (hD0 : 0 < D) (hD1 : D * M ≤ p) (hD2 : p < (D + 1) * M)
    (x y : ZMod p) :
    lab p M (x + y) = (lab p M x + lab p M y) % M ∨
      lab p M (x + y) = (lab p M x + lab p M y + 1) % M := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  set i := lab p M x with hi
  set j := lab p M y with hj
  obtain ⟨hx1, hx2⟩ := (mem_cell hM).1 (mem_cell_lab (M := M) x)
  obtain ⟨hy1, hy2⟩ := (mem_cell hM).1 (mem_cell_lab (M := M) y)
  rw [← hi] at hx1 hx2
  rw [← hj] at hy1 hy2
  have a1 := bnd_add_le (p := p) hM i j
  have a2 := bnd_le_add (p := p) hM (i + 1) (j + 1)
  have e : i + 1 + (j + 1) = i + j + 2 := by ring
  rw [e] at a2
  set s := x.val + y.val with hs
  have hs1 : bnd p M (i + j) ≤ s := by omega
  have hs2 : s < bnd p M (i + j + 2) := by omega
  -- the extended cell `k'` containing `s`
  obtain ⟨k', hk', hk1, hk2⟩ : ∃ k', (k' = i + j ∨ k' = i + j + 1) ∧ bnd p M k' ≤ s ∧
      s < bnd p M (k' + 1) := by
    by_cases h : s < bnd p M (i + j + 1)
    · exact ⟨i + j, Or.inl rfl, hs1, h⟩
    · exact ⟨i + j + 1, Or.inr rfl, by omega, hs2⟩
  set r := k' % M with hr
  set q := k' / M with hq
  have hk'eq : k' = r + q * M := by rw [hr, hq]; have := Nat.mod_add_div k' M; linarith
  have hrM : r < M := Nat.mod_lt _ hM
  have b1 : bnd p M k' = bnd p M r + q * p := by rw [hk'eq]; exact bnd_add_mul hM r q
  have b2 : bnd p M (k' + 1) = bnd p M (r + 1) + q * p := by
    rw [show k' + 1 = (r + 1) + q * M by rw [hk'eq]; ring]; exact bnd_add_mul hM (r + 1) q
  have hb_le : bnd p M (r + 1) ≤ p := by
    have := bnd_mono (p := p) hM (show r + 1 ≤ M from hrM)
    rwa [bnd_M hM] at this
  have hzval : (x + y).val = s - q * p := by
    rw [ZMod.val_add]
    have hlt : s - q * p < p := by omega
    have : s % p = (s - q * p) % p := by
      have : s = (s - q * p) + q * p := by omega
      conv_lhs => rw [this]
      simp
    rw [this, Nat.mod_eq_of_lt hlt]
  have hcell : (x + y) ∈ cell p M r := by
    rw [mem_cell hM, hzval]; omega
  have := lab_eq_of_mem_cell hcell
  rcases hk' with h | h
  · left; rw [this, hr, h]
  · right; rw [this, hr, h]

end TuriMath.CameronErdos.Lemmas
