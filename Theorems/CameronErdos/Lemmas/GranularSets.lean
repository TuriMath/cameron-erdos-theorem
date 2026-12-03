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
open Finset ZMod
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


lemma card_le_of_val_mem {X : Finset (ZMod p)} {lo c : ℕ}
    (h : ∀ z ∈ X, lo ≤ z.val ∧ z.val < lo + c) : X.card ≤ c := by
  classical
  have : X.card ≤ (Finset.Ico lo (lo + c)).card := by
    refine Finset.card_le_card_of_injOn (fun z => z.val) ?_ ?_
    · intro z hz; rw [Finset.mem_coe, Finset.mem_Ico]; exact h z hz
    · intro a _ b _ hab; exact ZMod.val_injective p hab
  simpa using this

/-- Elements of `A ∩ I_k` at distance `≥ c` above the bottom of the cell. -/
lemma zset0 {M D : ℕ} (hM : 0 < M) (hD1 : D * M ≤ p) (hD2 : p < (D + 1) * M) {k : ℕ}
    (A : Finset (ZMod p)) (c : ℕ) :
    ∃ Z ⊆ A, (∀ z ∈ Z, z ∈ cell p M k) ∧ ((cell p M k).filter (· ∈ A)).card ≤ Z.card + c ∧
      ∀ z ∈ Z, ∃ w, z.val = bnd p M k + w ∧ c ≤ w := by
  classical
  refine ⟨((cell p M k).filter (· ∈ A)).filter fun z => bnd p M k + c ≤ z.val, ?_, ?_, ?_, ?_⟩
  · intro z hz; exact (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).2
  · intro z hz; exact (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).1
  · have h1 := Finset.card_filter_add_card_filter_not (s := (cell p M k).filter (· ∈ A))
      (fun z : ZMod p => bnd p M k + c ≤ z.val)
    have h2 : ((((cell p M k).filter (· ∈ A))).filter fun z => ¬ bnd p M k + c ≤ z.val).card ≤ c := by
      refine card_le_of_val_mem (lo := bnd p M k) fun z hz => ?_
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
      have := ((mem_cell hM).1 (Finset.mem_filter.1 hz1).1).1
      omega
    omega
  · intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    have := ((mem_cell hM).1 (Finset.mem_filter.1 hz1).1).1
    exact ⟨z.val - bnd p M k, by omega, by omega⟩

/-- Elements of `A ∩ I_k` at distance `≥ c` below the top of the cell. -/
lemma zset1 {M D : ℕ} (hM : 0 < M) (hD1 : D * M ≤ p) (hD2 : p < (D + 1) * M) {k : ℕ}
    (A : Finset (ZMod p)) {c : ℕ} (hc : c ≤ D) :
    ∃ Z ⊆ A, (∀ z ∈ Z, z ∈ cell p M k) ∧ ((cell p M k).filter (· ∈ A)).card ≤ Z.card + c ∧
      ∀ z ∈ Z, ∃ w, z.val + 1 + w = bnd p M (k + 1) ∧ c ≤ w := by
  classical
  have hdk := bnd_succ_sub hM hD1 hD2 k
  have hmono := bnd_mono (p := p) hM (Nat.le_succ k)
  refine ⟨((cell p M k).filter (· ∈ A)).filter fun z => c + 1 + z.val ≤ bnd p M (k + 1), ?_, ?_, ?_, ?_⟩
  · intro z hz; exact (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).2
  · intro z hz; exact (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).1
  · have h1 := Finset.card_filter_add_card_filter_not (s := (cell p M k).filter (· ∈ A))
      (fun z : ZMod p => c + 1 + z.val ≤ bnd p M (k + 1))
    have h2 : ((((cell p M k).filter (· ∈ A))).filter
        fun z => ¬ c + 1 + z.val ≤ bnd p M (k + 1)).card ≤ c := by
      refine card_le_of_val_mem (lo := bnd p M (k + 1) - c) fun z hz => ?_
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
      have := ((mem_cell hM).1 (Finset.mem_filter.1 hz1).1).2
      omega
    omega
  · intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    have := ((mem_cell hM).1 (Finset.mem_filter.1 hz1).1).2
    exact ⟨bnd p M (k + 1) - 1 - z.val, by omega, by omega⟩

/-- Combining the representation counts over all admissible pairs. -/
lemma repC_gset_ge {M : ℕ} (S : Finset ℕ) (δ k : ℕ) (z : ZMod p) (r : ℕ)
    (h : ∀ q ∈ pairs M S δ k, r ≤ repC (cell p M q.1) (cell p M q.2) z) :
    (pairs M S δ k).card * r ≤ repC (gset p M S) (gset p M S) z := by
  classical
  have hdisj : ∀ q ∈ pairs M S δ k, ∀ q' ∈ pairs M S δ k, q ≠ q' →
      Disjoint ((cell p M q.1).filter fun x => z - x ∈ cell p M q.2)
        ((cell p M q'.1).filter fun x => z - x ∈ cell p M q'.2) := by
    intro q _ q' _ hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    obtain ⟨h1', h2'⟩ := Finset.mem_filter.1 hx'
    apply hne
    have e1 := (lab_eq_of_mem_cell h1).symm.trans (lab_eq_of_mem_cell h1')
    have e2 := (lab_eq_of_mem_cell h2).symm.trans (lab_eq_of_mem_cell h2')
    exact Prod.ext e1 e2
  calc (pairs M S δ k).card * r = ∑ _q ∈ pairs M S δ k, r := by simp
    _ ≤ ∑ q ∈ pairs M S δ k, ((cell p M q.1).filter fun x => z - x ∈ cell p M q.2).card :=
        Finset.sum_le_sum h
    _ = ((pairs M S δ k).biUnion fun q => (cell p M q.1).filter fun x => z - x ∈ cell p M q.2).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ repC (gset p M S) (gset p M S) z := by
        unfold repC
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.1 hx
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hxq
        have hqS := (Finset.mem_filter.1 hq).1
        rw [Finset.mem_product] at hqS
        refine Finset.mem_filter.2 ⟨?_, ?_⟩
        · rw [mem_gset, lab_eq_of_mem_cell h1]; exact hqS.1
        · rw [mem_gset, lab_eq_of_mem_cell h2]; exact hqS.2


lemma good_z {M D : ℕ} (hM : 0 < M) (hD0 : 0 < D) (hD1 : D * M ≤ p) (hD2 : p < (D + 1) * M)
    {S : Finset ℕ} (hS : S ⊆ Finset.range M) (A : Finset (ZMod p)) {c : ℕ} (hc2 : 2 ≤ c)
    (hcD : c ≤ D) {δ : ℕ} (hδ : δ ≤ 1) {k : ℕ} (hk : k ∈ S) :
    ∃ Z ⊆ A, (∀ z ∈ Z, z ∈ cell p M k) ∧ ((cell p M k).filter (· ∈ A)).card ≤ Z.card + c ∧
      ∀ z ∈ Z, (pairs M S δ k).card * (c - 1) ≤ repC (gset p M S) (gset p M S) z := by
  have hkM : k < M := Finset.mem_range.1 (hS hk)
  have hpair : ∀ q ∈ pairs M S δ k, q.1 < M ∧ q.2 < M ∧ (q.1 + q.2 + δ) % M = k := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
    exact ⟨Finset.mem_range.1 (hS h3), Finset.mem_range.1 (hS h4), h2⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hδ with rfl | rfl
  · obtain ⟨Z, hZA, hZc, hcard, hw⟩ := zset0 (k := k) hM hD1 hD2 A c
    refine ⟨Z, hZA, hZc, hcard, fun z hz => ?_⟩
    obtain ⟨w, hw1, hw2⟩ := hw z hz
    refine repC_gset_ge S 0 k z (c - 1) fun q hq => ?_
    obtain ⟨h1, h2, h3⟩ := hpair q hq
    have := repC_cell_ge0 hM hD0 hD1 hD2 h1 h2 hkM (by simpa using h3) (hZc z hz) hw1 (by omega)
    omega
  · obtain ⟨Z, hZA, hZc, hcard, hw⟩ := zset1 (k := k) hM hD1 hD2 A hcD
    refine ⟨Z, hZA, hZc, hcard, fun z hz => ?_⟩
    obtain ⟨w, hw1, hw2⟩ := hw z hz
    refine repC_gset_ge S 1 k z (c - 1) fun q hq => ?_
    obtain ⟨h1, h2, h3⟩ := hpair q hq
    have := repC_cell_ge1 hM hD0 hD1 hD2 h1 h2 hkM h3 (hZc z hz) hw1 (by omega)
    omega


/-- **Core of Green's Proposition 4.**  If the granular set `G(S)` has more than `η p²` additive
triples, and each cell of `S` contains an `ε`-fraction of `A`, then at least `η ε p / 128` elements
`z ∈ A` have at least `η ε p / 128` representations `z = x + y` with `x, y ∈ G(S)`. -/
theorem exists_big_z {M D : ℕ} (hM : 0 < M) (hD1 : D * M ≤ p) (hD2 : p < (D + 1) * M)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hεD : 8 ≤ ε * D)
    {S : Finset ℕ} (hS : S ⊆ Finset.range M) (A : Finset (ZMod p))
    (hSA : ∀ i ∈ S, ε * ((cell p M i).card : ℝ) ≤ ((cell p M i).filter (· ∈ A)).card)
    (htrip : η * (p : ℝ) ^ 2 < solCount (gset p M S) (gset p M S) (gset p M S)) :
    ∃ Z ⊆ A, η * ε * p / 128 ≤ Z.card ∧
      ∀ z ∈ Z, η * ε * p / 128 ≤ (repC (gset p M S) (gset p M S) z : ℝ) := by
  classical
  have hDr : (8 : ℝ) ≤ ε * D := hεD
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · rw [h] at hDr; simp at hDr; linarith
    · exact h
  have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD0
  have hDge8 : (8 : ℝ) ≤ D := by nlinarith
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpr : (D : ℝ) * M ≤ p := by exact_mod_cast hD1
  have hpr2 : (p : ℝ) < (D + 1) * M := by exact_mod_cast hD2
  have hMD : (p : ℝ) ≤ 2 * (M * D) := by nlinarith
  -- Step 1: many cell triples
  have hsol := solCount_gset_le hM hD0 hD1 hD2 S
  have hsolr : ((solCount (gset p M S) (gset p M S) (gset p M S) : ℕ) : ℝ) ≤
      ((D : ℝ) + 1) ^ 2 * (((wset M S 0).card : ℝ) + (wset M S 1).card) := by exact_mod_cast hsol
  have hWsum : η * M ^ 2 / 4 < ((wset M S 0).card : ℝ) + (wset M S 1).card := by
    have h1 : η * ((D : ℝ) * M) ^ 2 ≤ η * (p : ℝ) ^ 2 := by
      have : ((D : ℝ) * M) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hpr 2
      exact mul_le_mul_of_nonneg_left this hη.le
    have h2 : η * ((D : ℝ) * M) ^ 2 < ((D : ℝ) + 1) ^ 2 * (((wset M S 0).card : ℝ) + (wset M S 1).card) := by
      linarith
    by_contra hcon
    push Not at hcon
    have h3 : ((D : ℝ) + 1) ^ 2 * (((wset M S 0).card : ℝ) + (wset M S 1).card) ≤
        ((D : ℝ) + 1) ^ 2 * (η * M ^ 2 / 4) := mul_le_mul_of_nonneg_left hcon (by positivity)
    have h4 : ((D : ℝ) + 1) ^ 2 * (η * M ^ 2 / 4) ≤ η * ((D : ℝ) * M) ^ 2 := by
      have : ((D : ℝ) + 1) ^ 2 ≤ 4 * (D : ℝ) ^ 2 := by nlinarith
      have hηM : 0 ≤ η * (M : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  set ν : ℝ := η * M / 16 with hν
  have hν0 : 0 ≤ ν := by positivity
  obtain ⟨δ, hδ, hWδ⟩ : ∃ δ, δ ≤ 1 ∧ 2 * (M : ℝ) * ν < (wset M S δ).card := by
    by_contra hcon
    push Not at hcon
    have a0 := hcon 0 (by norm_num)
    have a1 := hcon 1 (by norm_num)
    have : η * (M : ℝ) ^ 2 / 4 = 4 * M * ν := by rw [hν]; ring
    nlinarith
  obtain ⟨K, hKS, hKc, hKn⟩ := exists_K hM hS δ hν0 hWδ
  -- Step 2: the sets of good `z`
  set c : ℕ := ⌈ε * D / 2⌉₊ with hc
  have hc1 : ε * D / 2 ≤ c := Nat.le_ceil _
  have hc2 : (c : ℝ) < ε * D / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hc4 : 4 ≤ c := by
    have : (4 : ℝ) ≤ c := by linarith
    exact_mod_cast this
  have hcD : c ≤ D := by
    have : (c : ℝ) ≤ D := by nlinarith
    exact_mod_cast this
  have hZ := fun k (hk : k ∈ S) => good_z hM hD0 hD1 hD2 hS A (c := c) (by omega) hcD hδ hk
  choose! Zf hZfA hZfc hZfcard hZfrep using hZ
  have hKS' : ∀ k ∈ K, k ∈ S := fun k hk => hKS hk
  have h6 : η * ε * p / 128 ≤ ν * (ε * D / 4) := by
    have h0 : 0 ≤ η * ε := by positivity
    have h7 := mul_le_mul_of_nonneg_left hMD h0
    have e : ν * (ε * D / 4) = η * ε * (2 * (M * D)) / 128 := by rw [hν]; ring
    rw [e]; linarith
  -- the bound on each `Z_k`
  have hcardk : ∀ k ∈ K, ε * D / 4 ≤ ((Zf k).card : ℝ) := by
    intro k hk
    have h1 := hSA k (hKS' k hk)
    have h2 := hZfcard k (hKS' k hk)
    have h3 : (D : ℝ) ≤ (cell p M k).card := by
      exact_mod_cast card_cell_ge hM hD1 hD2 (Finset.mem_range.1 (hS (hKS' k hk)))
    have h2' : (((cell p M k).filter (· ∈ A)).card : ℝ) ≤ (Zf k).card + c := by exact_mod_cast h2
    nlinarith
  have hrepk : ∀ k ∈ K, ∀ z ∈ Zf k, η * ε * p / 128 ≤ (repC (gset p M S) (gset p M S) z : ℝ) := by
    intro k hk z hz
    have h1 := hZfrep k (hKS' k hk) z hz
    have h1' : ((pairs M S δ k).card : ℝ) * ((c - 1 : ℕ) : ℝ) ≤ repC (gset p M S) (gset p M S) z := by
      exact_mod_cast h1
    have h2 := hKn k hk
    have h3 : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have h4 : ε * D / 4 ≤ (c : ℝ) - 1 := by nlinarith
    have h5 : ν * (ε * D / 4) ≤ ((pairs M S δ k).card : ℝ) * ((c - 1 : ℕ) : ℝ) := by
      rw [h3]
      exact mul_le_mul h2 h4 (by positivity) (by positivity)
    linarith
  -- assemble
  refine ⟨K.biUnion Zf, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.1 hz
    exact hZfA k (hKS' k hk) hzk
  · have hdisj : (K : Set ℕ).PairwiseDisjoint Zf := by
      intro k hk k' hk' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz hz'
      exact hne ((lab_eq_of_mem_cell (hZfc k (hKS' k hk) z hz)).symm.trans
        (lab_eq_of_mem_cell (hZfc k' (hKS' k' hk') z hz')))
    rw [Finset.card_biUnion hdisj]
    push_cast
    have : (K.card : ℝ) * (ε * D / 4) ≤ ∑ k ∈ K, ((Zf k).card : ℝ) := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ hcardk
    have : ν * (ε * D / 4) ≤ (K.card : ℝ) * (ε * D / 4) :=
      mul_le_mul_of_nonneg_right hKc.le (by positivity)
    linarith
  · intro z hz
    obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.1 hz
    exact hrepk k hk z hzk


lemma sm_nonneg (A : Finset (ZMod p)) (L : ℕ) (hL : 1 ≤ L) (y : ZMod p) : 0 ≤ sm A L y := by
  classical
  unfold sm
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) (by linarith)
  split_ifs <;> norm_num

/-- On a cell where `A` has relative density `≥ ε`, the smoothing `a₁` is at least `ε/3`. -/
lemma sm_ge {M D : ℕ} (hM : 0 < M) (hD0 : 0 < D) (hD1 : D * M ≤ p) (hD2 : p < (D + 1) * M)
    {ε : ℝ} (A : Finset (ZMod p)) {i : ℕ} (hi : i < M)
    (hSA : ε * ((cell p M i).card : ℝ) ≤ ((cell p M i).filter (· ∈ A)).card)
    (hε : 0 ≤ ε) {y : ZMod p} (hy : y ∈ cell p M i) : ε / 3 ≤ sm A (D + 1) y := by
  classical
  have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD0
  have hcnt : ((cell p M i).filter (· ∈ A)).card ≤
      ((Finset.Icc (-(((D + 1 : ℕ) : ℤ) - 1)) (((D + 1 : ℕ) : ℤ) - 1)).filter
        (fun j : ℤ => y + (j : ZMod p) ∈ A)).card := by
    refine Finset.card_le_card_of_injOn (fun x => (x.val : ℤ) - y.val) ?_ ?_
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨hxa, hxb⟩ := (mem_cell hM).1 hx1
      obtain ⟨hya, hyb⟩ := (mem_cell hM).1 hy
      have hdi := (bnd_succ_sub hM hD1 hD2 i).2
      have hmono := bnd_mono (p := p) hM (Nat.le_succ i)
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by push_cast; omega, by push_cast; omega⟩, ?_⟩
      have : y + (((x.val : ℤ) - y.val : ℤ) : ZMod p) = x := by
        push_cast; simp
      rw [this]; exact hx2
    · intro a _ b _ hab
      simp only at hab
      exact ZMod.val_injective p (by exact_mod_cast (sub_left_inj.1 hab))
  have hsum : ((((Finset.Icc (-(((D + 1 : ℕ) : ℤ) - 1)) (((D + 1 : ℕ) : ℤ) - 1)).filter
        (fun j : ℤ => y + (j : ZMod p) ∈ A)).card : ℕ) : ℝ) =
      ∑ j ∈ Finset.Icc (-(((D + 1 : ℕ) : ℤ) - 1)) (((D + 1 : ℕ) : ℤ) - 1),
        if y + (j : ZMod p) ∈ A then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  unfold sm
  rw [← hsum]
  have hcell : (D : ℝ) ≤ (cell p M i).card := by exact_mod_cast card_cell_ge hM hD1 hD2 hi
  have hcntr : ((cell p M i).filter (· ∈ A)).card ≤ (((Finset.Icc (-(((D + 1 : ℕ) : ℤ) - 1))
      (((D + 1 : ℕ) : ℤ) - 1)).filter (fun j : ℤ => y + (j : ZMod p) ∈ A)).card : ℝ) := by
    exact_mod_cast hcnt
  have hpos : (0 : ℝ) < 2 * ((D + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
  rw [le_div_iff₀ hpos]
  have e : (2 * ((D + 1 : ℕ) : ℝ) - 1) = 2 * D + 1 := by push_cast; ring
  rw [e]
  have h1 : ε * D ≤ (((Finset.Icc (-(((D + 1 : ℕ) : ℤ) - 1)) (((D + 1 : ℕ) : ℤ) - 1)).filter
      (fun j : ℤ => y + (j : ZMod p) ∈ A)).card : ℝ) := by
    nlinarith
  nlinarith


/-- The set `T` of well-populated cells (Green's `T`). -/
noncomputable def tset (p M : ℕ) [NeZero p] (ε : ℝ) (A : Finset (ZMod p)) : Finset ℕ := by
  classical exact (Finset.range M).filter fun i =>
    ε * ((cell p M i).card : ℝ) ≤ ((cell p M i).filter (· ∈ A)).card

lemma tset_subset (M : ℕ) (ε : ℝ) (A : Finset (ZMod p)) : tset p M ε A ⊆ Finset.range M := by
  classical
  intro i hi; exact (Finset.mem_filter.1 hi).1

lemma tset_dense {M : ℕ} {ε : ℝ} {A : Finset (ZMod p)} {i : ℕ} (hi : i ∈ tset p M ε A) :
    ε * ((cell p M i).card : ℝ) ≤ ((cell p M i).filter (· ∈ A)).card := by
  classical exact (Finset.mem_filter.1 hi).2

/-- Convolution lower bound: `a₁ * a₁ (z) ≥ (ε/3)² · #{x ∈ G, z - x ∈ G}`. -/
lemma rconv_sm_ge {M D : ℕ} (hM : 0 < M) (hD0 : 0 < D) (hD1 : D * M ≤ p) (hD2 : p < (D + 1) * M)
    {ε : ℝ} (hε : 0 ≤ ε) (A : Finset (ZMod p)) (z : ZMod p) :
    (ε / 3) ^ 2 * (repC (gset p M (tset p M ε A)) (gset p M (tset p M ε A)) z : ℝ) ≤
      rconv (sm A (D + 1)) (sm A (D + 1)) z := by
  classical
  have hge : ∀ y ∈ gset p M (tset p M ε A), ε / 3 ≤ sm A (D + 1) y := by
    intro y hy
    rw [mem_gset] at hy
    exact sm_ge hM hD0 hD1 hD2 A (Finset.mem_range.1 (tset_subset M ε A hy)) (tset_dense hy) hε
      (mem_cell_lab y)
  unfold rconv repC
  calc (ε / 3) ^ 2 * (((gset p M (tset p M ε A)).filter fun x =>
        z - x ∈ gset p M (tset p M ε A)).card : ℝ)
      = ∑ _x ∈ (gset p M (tset p M ε A)).filter (fun x => z - x ∈ gset p M (tset p M ε A)),
          (ε / 3) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ x ∈ (gset p M (tset p M ε A)).filter (fun x => z - x ∈ gset p M (tset p M ε A)),
          sm A (D + 1) x * sm A (D + 1) (z - x) := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
        rw [sq]
        exact mul_le_mul (hge x h1) (hge _ h2) (by positivity) (sm_nonneg A _ (by omega) x)
    _ ≤ ∑ x, sm A (D + 1) x * sm A (D + 1) (z - x) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
          mul_nonneg (sm_nonneg A _ (by omega) x) (sm_nonneg A _ (by omega) _)

/-- **Green's Proposition 4** (cell version).  If `A ⊆ Z/pZ` is sum-free and `1` is a good length
for `A` (every large-spectrum frequency `r` satisfies `‖r/p‖ ≤ (8(D+1))⁻¹ (θ/|Â(r)|)^{1/2}`,
`θ = δ p`, `δ = η² ε⁴ / 20000`), then the granularization `G(T)` of `A` has at most `η p²`
additive triples. -/
theorem solCount_gset_tset_le {M D : ℕ} (hM : 0 < M) (hD1 : D * M ≤ p) (hD2 : p < (D + 1) * M)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) (hεD : 8 ≤ ε * D)
    (A : Finset (ZMod p)) (hA : solCount A A A = 0)
    (hgood : ∀ r ∈ spectrum A (η ^ 2 * ε ^ 4 / 20000 * p),
      circDist r ≤ 1 / (8 * ((D + 1 : ℕ) : ℝ)) *
        Real.sqrt ((η ^ 2 * ε ^ 4 / 20000 * p) / ‖𝓕 (ind A) r‖)) :
    (solCount (gset p M (tset p M ε A)) (gset p M (tset p M ε A)) (gset p M (tset p M ε A)) : ℝ)
      ≤ η * (p : ℝ) ^ 2 := by
  classical
  by_contra hcon
  push Not at hcon
  have hDr : (8 : ℝ) ≤ ε * D := hεD
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · rw [h] at hDr; simp at hDr; linarith
    · exact h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  obtain ⟨Z, hZA, hZc, hZrep⟩ := exists_big_z hM hD1 hD2 hε hε1 hη hεD (tset_subset M ε A) A
    (fun i hi => tset_dense hi) hcon
  set ρ : ℝ := η * ε * p / 128 with hρ
  set θ : ℝ := η ^ 2 * ε ^ 4 / 20000 * p with hθ
  set τ : ℝ := (ε / 3) ^ 2 * ρ with hτ
  have hρ0 : 0 < ρ := by positivity
  have hτ0 : 0 < τ := by positivity
  have hθ0 : 0 < θ := by positivity
  have hbad := card_bad_mul_sq_le A hA hθ0 (D + 1) (by omega) hgood hτ0
  have hZsub : Z ⊆ A.filter fun n => τ ≤ rconv (sm A (D + 1)) (sm A (D + 1)) n := by
    intro z hz
    refine Finset.mem_filter.2 ⟨hZA hz, ?_⟩
    have := rconv_sm_ge hM hD0 hD1 hD2 hε.le A z
    have h2 := hZrep z hz
    calc τ = (ε / 3) ^ 2 * ρ := rfl
      _ ≤ (ε / 3) ^ 2 * (repC _ _ z : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := this
  have hcardZ : ρ ≤ ((A.filter fun n => τ ≤ rconv (sm A (D + 1)) (sm A (D + 1)) n).card : ℝ) :=
    hZc.trans (by exact_mod_cast Finset.card_le_card hZsub)
  have hAp : (A.card : ℝ) ≤ p := by
    have := Finset.card_le_univ A
    rw [ZMod.card] at this
    exact_mod_cast this
  have h1 : ρ * τ ^ 2 ≤ θ ^ 2 * p := by
    calc ρ * τ ^ 2 ≤ _ * τ ^ 2 := mul_le_mul_of_nonneg_right hcardZ (by positivity)
      _ ≤ θ ^ 2 * A.card := hbad
      _ ≤ θ ^ 2 * p := mul_le_mul_of_nonneg_left hAp (by positivity)
  -- numerics: `θ² p < ρ τ²`
  have hw : 0 < η ^ 3 * ε ^ 7 := by positivity
  have hηε : η * ε ≤ 1 := by nlinarith
  have e1 : ρ * τ ^ 2 = η ^ 3 * ε ^ 7 * (p : ℝ) ^ 3 / 169869312 := by
    rw [hτ, hρ]; ring
  have e2 : θ ^ 2 * p = (η ^ 3 * ε ^ 7) * (η * ε) * (p : ℝ) ^ 3 / 400000000 := by
    rw [hθ]; ring
  rw [e1, e2] at h1
  have hp3 : 0 < (p : ℝ) ^ 3 := by positivity
  have : (η ^ 3 * ε ^ 7) * (η * ε) * (p : ℝ) ^ 3 / 400000000 ≤
      (η ^ 3 * ε ^ 7) * 1 * (p : ℝ) ^ 3 / 400000000 := by
    gcongr
  nlinarith [mul_pos hw hp3]

end TuriMath.CameronErdos.Lemmas
