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

namespace TuriMath.CameronErdos.Lemmas
open Finset
variable {p : ℕ} [NeZero p]

/-- Number of `x ∈ X` with `z - x ∈ X'`. -/
def repC (X X' : Finset (ZMod p)) (z : ZMod p) : ℕ := by
  classical exact (X.filter fun x => z - x ∈ X').card

/-- **Representation count, type 0.** If `(i+j) % M = k`, `z ∈ I_k` is at distance `w ≥ 2` above the
bottom of `I_k`, then `z` has at least `w - 1` representations `z = x + y`, `x ∈ I_i`, `y ∈ I_j`. -/
lemma repC_cell_ge0 {M D : ℕ} (hM : 0 < M) (hD0 : 0 < D) (hD1 : D * M ≤ p)
    (hD2 : p < (D + 1) * M) {i j k : ℕ} (hi : i < M) (hj : j < M) (hk : k < M)
    (hijk : (i + j) % M = k) {z : ZMod p} (hz : z ∈ cell p M k) {w : ℕ}
    (hw : z.val = bnd p M k + w) (hw2 : 2 ≤ w) :
    w - 1 ≤ repC (cell p M i) (cell p M j) z := by
  classical
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  obtain ⟨hz1, hz2⟩ := (mem_cell hM).1 hz
  have hdk := bnd_succ_sub hM hD1 hD2 k
  have hdi := bnd_succ_sub hM hD1 hD2 i
  have hdj := bnd_succ_sub hM hD1 hD2 j
  have hmono_i := bnd_mono (p := p) hM (Nat.le_succ i)
  have hmono_j := bnd_mono (p := p) hM (Nat.le_succ j)
  have hmono_k := bnd_mono (p := p) hM (Nat.le_succ k)
  have hbi : bnd p M (i + 1) ≤ p := by
    have := bnd_mono (p := p) hM (show i + 1 ≤ M from hi); rwa [bnd_M hM] at this
  have hbj : bnd p M (j + 1) ≤ p := by
    have := bnd_mono (p := p) hM (show j + 1 ≤ M from hj); rwa [bnd_M hM] at this
  -- the relation between the boundaries
  obtain ⟨c, hc⟩ : ∃ c, i + j = k + c * M := ⟨(i + j) / M, by
    have := Nat.mod_add_div (i + j) M; rw [hijk] at this; linarith⟩
  have hbm : bnd p M (i + j) = bnd p M k + c * p := by
    rw [hc]; exact bnd_add_mul hM k c
  have a1 := bnd_add_le (p := p) hM i j
  have a2 := bnd_le_add (p := p) hM i j
  have hmi := bnd_mono (p := p) hM (show i ≤ i + j by omega)
  have hsub : (Finset.Ico 1 w).image (fun a => (((bnd p M i + a : ℕ)) : ZMod p)) ⊆
      (cell p M i).filter fun x => z - x ∈ cell p M j := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_Ico] at ha
    have hxv : ((bnd p M i + a : ℕ) : ZMod p).val = bnd p M i + a :=
      ZMod.val_natCast_of_lt (by omega)
    rw [Finset.mem_filter]
    refine ⟨(mem_cell hM).2 ⟨by omega, by omega⟩, ?_⟩
    -- compute `z - x`
    set η := bnd p M i + bnd p M j - bnd p M (i + j) with hη
    have hv0 : bnd p M j + (w - a - η) < bnd p M (j + 1) := by omega
    have hzx : z - ((bnd p M i + a : ℕ) : ZMod p) = ((bnd p M j + (w - a - η) : ℕ) : ZMod p) := by
      have hzz : z = ((bnd p M k + w : ℕ) : ZMod p) := by
        rw [← hw]; exact (ZMod.natCast_zmod_val z).symm
      rw [sub_eq_iff_eq_add, hzz]
      have : bnd p M k + w + c * p = (bnd p M j + (w - a - η)) + (bnd p M i + a) := by omega
      have h2 := congrArg (fun n : ℕ => (n : ZMod p)) this
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at h2
      push_cast
      rw [h2]
    rw [hzx]
    refine (mem_cell hM).2 ⟨?_, ?_⟩
    · rw [ZMod.val_natCast_of_lt (by omega)]; omega
    · rw [ZMod.val_natCast_of_lt (by omega)]; omega
  have hcard : ((Finset.Ico 1 w).image (fun a => (((bnd p M i + a : ℕ)) : ZMod p))).card = w - 1 := by
    rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    have h1 : ((bnd p M i + a : ℕ) : ZMod p).val = bnd p M i + a := ZMod.val_natCast_of_lt (by omega)
    have h2 : ((bnd p M i + b : ℕ) : ZMod p).val = bnd p M i + b := ZMod.val_natCast_of_lt (by omega)
    have := congrArg ZMod.val hab
    simp only at this
    omega
  calc w - 1 = _ := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub


/-- **Representation count, type 1.** If `(i+j+1) % M = k`, `z ∈ I_k` is at distance `w ≥ 2` below the
top of `I_k` (`z + 1 + w = bnd (k+1)`), then `z` has at least `w - 1` representations. -/
lemma repC_cell_ge1 {M D : ℕ} (hM : 0 < M) (hD0 : 0 < D) (hD1 : D * M ≤ p)
    (hD2 : p < (D + 1) * M) {i j k : ℕ} (hi : i < M) (hj : j < M) (hk : k < M)
    (hijk : (i + j + 1) % M = k) {z : ZMod p} (hz : z ∈ cell p M k) {w : ℕ}
    (hw : z.val + 1 + w = bnd p M (k + 1)) (hw2 : 2 ≤ w) :
    w - 1 ≤ repC (cell p M i) (cell p M j) z := by
  classical
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  obtain ⟨hz1, hz2⟩ := (mem_cell hM).1 hz
  have hdk := bnd_succ_sub hM hD1 hD2 k
  have hdi := bnd_succ_sub hM hD1 hD2 i
  have hdj := bnd_succ_sub hM hD1 hD2 j
  have hmono_i := bnd_mono (p := p) hM (Nat.le_succ i)
  have hmono_j := bnd_mono (p := p) hM (Nat.le_succ j)
  have hmono_k := bnd_mono (p := p) hM (Nat.le_succ k)
  have hbi : bnd p M (i + 1) ≤ p := by
    have := bnd_mono (p := p) hM (show i + 1 ≤ M from hi); rwa [bnd_M hM] at this
  have hbj : bnd p M (j + 1) ≤ p := by
    have := bnd_mono (p := p) hM (show j + 1 ≤ M from hj); rwa [bnd_M hM] at this
  obtain ⟨c, hc⟩ : ∃ c, i + 1 + (j + 1) = (k + 1) + c * M := ⟨(i + j + 1) / M, by
    have := Nat.mod_add_div (i + j + 1) M; rw [hijk] at this; linarith⟩
  have hbm : bnd p M (i + 1 + (j + 1)) = bnd p M (k + 1) + c * p := by
    rw [hc]; exact bnd_add_mul hM (k + 1) c
  have a1 := bnd_add_le (p := p) hM (i + 1) (j + 1)
  have a2 := bnd_le_add (p := p) hM (i + 1) (j + 1)
  have hsub : (Finset.Ico 1 w).image (fun a => (((bnd p M (i + 1) - 1 - a : ℕ)) : ZMod p)) ⊆
      (cell p M i).filter fun x => z - x ∈ cell p M j := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_Ico] at ha
    have hxv : ((bnd p M (i + 1) - 1 - a : ℕ) : ZMod p).val = bnd p M (i + 1) - 1 - a :=
      ZMod.val_natCast_of_lt (by omega)
    rw [Finset.mem_filter]
    refine ⟨(mem_cell hM).2 ⟨by omega, by omega⟩, ?_⟩
    set η := bnd p M (i + 1) + bnd p M (j + 1) - bnd p M (i + 1 + (j + 1)) with hη
    have hzx : z - ((bnd p M (i + 1) - 1 - a : ℕ) : ZMod p) =
        ((bnd p M (j + 1) - η - (w - a) : ℕ) : ZMod p) := by
      have hzz : z = ((z.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val z).symm
      rw [sub_eq_iff_eq_add, hzz]
      have : z.val + c * p = (bnd p M (j + 1) - η - (w - a)) + (bnd p M (i + 1) - 1 - a) := by omega
      have h2 := congrArg (fun n : ℕ => (n : ZMod p)) this
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at h2
      rw [h2]
    rw [hzx]
    refine (mem_cell hM).2 ⟨?_, ?_⟩
    · rw [ZMod.val_natCast_of_lt (by omega)]; omega
    · rw [ZMod.val_natCast_of_lt (by omega)]; omega
  have hcard : ((Finset.Ico 1 w).image (fun a => (((bnd p M (i + 1) - 1 - a : ℕ)) : ZMod p))).card
      = w - 1 := by
    rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    have h1 : ((bnd p M (i + 1) - 1 - a : ℕ) : ZMod p).val = bnd p M (i + 1) - 1 - a :=
      ZMod.val_natCast_of_lt (by omega)
    have h2 : ((bnd p M (i + 1) - 1 - b : ℕ) : ZMod p).val = bnd p M (i + 1) - 1 - b :=
      ZMod.val_natCast_of_lt (by omega)
    have := congrArg ZMod.val hab
    simp only at this
    omega
  calc w - 1 = _ := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub


/-- The granular set `G(S) = ⋃_{i ∈ S} I_i`. -/
def gset (p M : ℕ) [NeZero p] (S : Finset ℕ) : Finset (ZMod p) := by
  classical exact univ.filter fun y => lab p M y ∈ S

lemma mem_gset {M : ℕ} {S : Finset ℕ} {y : ZMod p} : y ∈ gset p M S ↔ lab p M y ∈ S := by
  classical simp [gset]

/-- Cell triples `(i, j, k)` with `k ≡ i + j + δ (mod M)`. -/
def wset (M : ℕ) (S : Finset ℕ) (δ : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((S ×ˢ S) ×ˢ S).filter fun t => t.2 = (t.1.1 + t.1.2 + δ) % M

/-- Number of solutions in a granular set is at most `(D+1)²` times the number of cell triples. -/
lemma solCount_gset_le {M D : ℕ} (hM : 0 < M) (hD0 : 0 < D) (hD1 : D * M ≤ p)
    (hD2 : p < (D + 1) * M) (S : Finset ℕ) :
    solCount (gset p M S) (gset p M S) (gset p M S) ≤
      (D + 1) ^ 2 * ((wset M S 0).card + (wset M S 1).card) := by
  classical
  unfold solCount
  set X := (gset p M S ×ˢ gset p M S).filter fun q : ZMod p × ZMod p => q.1 + q.2 ∈ gset p M S
  let f : ZMod p × ZMod p → (ℕ × ℕ) × ℕ := fun q => ((lab p M q.1, lab p M q.2), lab p M (q.1 + q.2))
  have himg : X.image f ⊆ wset M S 0 ∪ wset M S 1 := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hq1
    rw [mem_gset] at hx hy hq2
    rw [Finset.mem_union]
    rcases lab_add hM hD0 hD1 hD2 q.1 q.2 with h | h
    · left
      simp only [wset, Finset.mem_filter, Finset.mem_product, f]
      exact ⟨⟨⟨hx, hy⟩, hq2⟩, by simpa using h⟩
    · right
      simp only [wset, Finset.mem_filter, Finset.mem_product, f]
      exact ⟨⟨⟨hx, hy⟩, hq2⟩, h⟩
  have hfib : ∀ t ∈ X.image f, (X.filter fun q => f q = t).card ≤ (D + 1) ^ 2 := by
    intro t ht
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 ht
    have hi := lab_lt hM q0.1
    have hj := lab_lt hM q0.2
    have : (X.filter fun q => f q = f q0) ⊆ cell p M (lab p M q0.1) ×ˢ cell p M (lab p M q0.2) := by
      intro q hq
      obtain ⟨_, hq2⟩ := Finset.mem_filter.1 hq
      simp only [f, Prod.mk.injEq] at hq2
      rw [Finset.mem_product, mem_cell_iff_lab, mem_cell_iff_lab]
      exact ⟨hq2.1.1, hq2.1.2⟩
    refine (Finset.card_le_card this).trans ?_
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul (card_cell_le hM hD1 hD2 hi) (card_cell_le hM hD1 hD2 hj)
  refine (Finset.card_le_mul_card_image X _ hfib).trans ?_
  refine Nat.mul_le_mul_left _ ?_
  exact (Finset.card_le_card himg).trans (Finset.card_union_le _ _)


/-- Pairs `(i, j) ∈ S²` with `i + j + δ ≡ k (mod M)`. -/
def pairs (M : ℕ) (S : Finset ℕ) (δ k : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun q => (q.1 + q.2 + δ) % M = k

lemma card_wset (M : ℕ) (S : Finset ℕ) (δ : ℕ) :
    (wset M S δ).card = ∑ k ∈ S, (pairs M S δ k).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t : (ℕ × ℕ) × ℕ => t.2) (t := S)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    refine Finset.card_nbij' (fun t => t.1) (fun q => (q, k)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [wset, pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht ⊢
      aesop
    · intro q hq
      simp only [wset, pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq ⊢
      aesop
    · intro t ht
      simp only [wset, Finset.mem_coe, Finset.mem_filter] at ht
      ext <;> simp [ht.2]
    · intro q _; rfl
  · intro t ht
    simp only [wset, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht
    exact ht.1.2

lemma card_pairs_le {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ Finset.range M) (δ k : ℕ) :
    (pairs M S δ k).card ≤ M := by
  classical
  have : (pairs M S δ k).card ≤ (Finset.range M).card := by
    refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
    · intro q hq
      simp only [pairs, Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hq
      exact hS hq.1.1
    · intro q hq q' hq' h
      simp only [pairs, Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hq hq'
      have hj := Finset.mem_range.1 (hS hq.1.2)
      have hj' := Finset.mem_range.1 (hS hq'.1.2)
      simp only at h
      have e : (q.1 + q.2 + δ) % M = (q'.1 + q'.2 + δ) % M := hq.2.trans hq'.2.symm
      rw [← h] at e
      have : q.2 % M = q'.2 % M := by
        have e1 : Nat.ModEq M (q.1 + q.2 + δ) (q.1 + q'.2 + δ) := e
        exact Nat.ModEq.add_left_cancel' q.1 (Nat.ModEq.add_right_cancel' δ e1)
      rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at this
      ext <;> simp [h, this]
  simpa using this

lemma exists_K {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ Finset.range M) (δ : ℕ) {ν : ℝ}
    (hν : 0 ≤ ν) (hW : 2 * M * ν < (wset M S δ).card) :
    ∃ K ⊆ S, ν < K.card ∧ ∀ k ∈ K, ν ≤ (pairs M S δ k).card := by
  classical
  refine ⟨S.filter fun k => ν ≤ (pairs M S δ k).card, Finset.filter_subset _ _, ?_,
    fun k hk => (Finset.mem_filter.1 hk).2⟩
  by_contra hcon
  push Not at hcon
  have h1 : ((wset M S δ).card : ℝ) ≤ (S.filter fun k => ν ≤ (pairs M S δ k).card).card * M +
      M * ν := by
    rw [card_wset]; push_cast
    rw [← Finset.sum_filter_add_sum_filter_not S (fun k => ν ≤ (pairs M S δ k).card)]
    have hA : ∑ k ∈ S.filter (fun k => ν ≤ (pairs M S δ k).card), ((pairs M S δ k).card : ℝ) ≤
        (S.filter fun k => ν ≤ (pairs M S δ k).card).card * (M : ℝ) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
      exact_mod_cast card_pairs_le hM hS δ k
    have hB : ∑ k ∈ S.filter (fun k => ¬ ν ≤ (pairs M S δ k).card), ((pairs M S δ k).card : ℝ) ≤
        M * ν := by
      calc _ ≤ ∑ _k ∈ S.filter (fun k => ¬ ν ≤ (pairs M S δ k).card), ν :=
            Finset.sum_le_sum fun k hk => (not_le.1 (Finset.mem_filter.1 hk).2).le
        _ = (S.filter fun k => ¬ ν ≤ (pairs M S δ k).card).card * ν := by simp
        _ ≤ M * ν := by
            have : (S.filter fun k => ¬ ν ≤ (pairs M S δ k).card).card ≤ M :=
              (Finset.card_le_card (Finset.filter_subset _ _)).trans
                (by simpa using Finset.card_le_card hS)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hν
    linarith
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have : (S.filter fun k => ν ≤ (pairs M S δ k).card).card * (M : ℝ) ≤ ν * M :=
    mul_le_mul_of_nonneg_right hcon hM'.le
  linarith

end TuriMath.CameronErdos.Lemmas
