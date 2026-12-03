import Mathlib
import Theorems.CameronErdos.Lemmas.Kneser.Kneser

/-!
# Cameron–Erdős, Lemma 5B: the Kneser step for the index-2 case (Euler)

Green, arXiv:math/0304058, proof of Proposition 7, Case 3: for `X ⊆ ℤ/tℤ` with `|X| < t/2` and
`|X − X| < 2|X| − t/3`, Kneser's theorem says `X − X` is a union of cosets of an index-2 subgroup.

Kneser's theorem itself is not in Mathlib at our pin.  We use the sorry-free Lean proof by
Bakšys and Dillies (`YaelDillies/misc-yd`, Apache-2.0) copied into `Lemmas/Kneser/`, and derive
exactly the case Green needs.
-/

open scoped Pointwise
open Finset

namespace TuriMath.CameronErdos.Lemmas

/-- The Kneser step of Green's Prop 7 (Case 3): `X − X` is an index-2 subgroup of `ℤ/tℤ`. -/
theorem kneser_index_two {t : ℕ} [NeZero t] (X : Finset (ZMod t)) (hX : X.Nonempty)
    (h1 : 2 * #X < t) (h3 : 3 * #(X - X) + t < 6 * #X) :
    ∃ H : AddSubgroup (ZMod t), H.index = 2 ∧ ((X - X : Finset (ZMod t)) : Set (ZMod t)) = H := by
  classical
  have hS : (X - X).Nonempty := hX.sub hX
  have hneg : X + -X = X - X := by
    ext z; simp [mem_add, sub_eq_add_neg]
  have hK := Finset.add_kneser X (-X)
  rw [hneg] at hK
  have hdX := Finset.card_addStab_dvd_card_add_addStab X (X - X)
  have hdX' := Finset.card_addStab_dvd_card_add_addStab (-X) (X - X)
  have hdS := Finset.card_addStab_dvd_card (X - X)
  have hneg' : #(-X) = #X := card_neg X
  have h0 : (0 : ZMod t) ∈ (X - X).addStab := Finset.zero_mem_addStab.2 hS
  -- the bounds `x ≤ A`, `x ≤ B`
  have hA : #X ≤ #(X + (X - X).addStab) := card_le_card (by
    intro x hx
    exact mem_add.2 ⟨x, hx, 0, h0, add_zero x⟩)
  have hB : #X ≤ #(-X + (X - X).addStab) := by
    rw [← hneg']
    exact card_le_card (by
      intro x hx
      exact mem_add.2 ⟨x, hx, 0, h0, add_zero x⟩)
  obtain ⟨a, ha⟩ := hdX
  obtain ⟨b, hb⟩ := hdX'
  obtain ⟨c, hc⟩ := hdS
  set h := #(X - X).addStab with hh
  set s := #(X - X) with hs
  set x := #X with hx
  have hpos : 0 < h := Finset.card_pos.2 ⟨0, h0⟩
  -- Lagrange
  have hsub : AddSubgroup.index (AddAction.stabilizer (ZMod t) ((X - X : Finset (ZMod t)) : Set (ZMod t)))
      * h = t := by
    have h1 := AddSubgroup.card_mul_index
      (AddAction.stabilizer (ZMod t) ((X - X : Finset (ZMod t)) : Set (ZMod t)))
    have h2 : Nat.card (AddAction.stabilizer (ZMod t) ((X - X : Finset (ZMod t)) : Set (ZMod t))) = h := by
      change Nat.card ((AddAction.stabilizer (ZMod t) ((X - X : Finset (ZMod t)) : Set (ZMod t)) :
        AddSubgroup (ZMod t)) : Set (ZMod t)) = h
      rw [← Finset.coe_addStab hS]
      simp [hh]
    rw [h2, Nat.card_zmod] at h1
    rw [mul_comm]; exact h1
  set i := AddSubgroup.index (AddAction.stabilizer (ZMod t) ((X - X : Finset (ZMod t)) : Set (ZMod t)))
    with hi
  have h3h : t < 3 * h := by
    rw [hs] at h3
    nlinarith
  have hi3 : i < 3 := by nlinarith
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h0' | h0'
    · rw [h0'] at hsub; have := NeZero.pos t; omega
    · exact h0'
  have hsh : h ≤ s := Nat.le_of_dvd (card_pos.2 hS) ⟨c, hc⟩
  have hi2 : i = 2 := by
    interval_cases i
    · nlinarith
    · rfl
  refine ⟨AddAction.stabilizer (ZMod t) ((X - X : Finset (ZMod t)) : Set (ZMod t)), hi2, ?_⟩
  rw [← Finset.coe_addStab hS]
  have ht2 : t = 2 * h := by rw [hi2] at hsub; omega
  have hc1 : c = 1 := by
    have hcpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h' | h'
      · rw [h', mul_zero] at hc; exact absurd hc (card_pos.2 hS).ne'
      · exact h'
    nlinarith
  have hsub' : (X - X).addStab ⊆ X - X := by
    intro z hz
    have := Finset.vadd_finset_addStab_subset (a := (0 : ZMod t)) (s := X - X)
      (by simpa using mem_sub.2 ⟨Classical.choose hX, Classical.choose_spec hX, Classical.choose hX,
        Classical.choose_spec hX, sub_self _⟩)
    exact this (by simpa using hz)
  congr 1
  symm
  exact eq_of_subset_of_card_le hsub' (by rw [← hs, hc, hc1, mul_one])

/-- The parity form of the Kneser step: `t` is even and all of `X` has one parity, i.e. all lifts of
`X` to `ℤ` have the same residue mod 2. -/
theorem kneser_parity {t : ℕ} [NeZero t] (X : Finset (ZMod t)) (hX : X.Nonempty)
    (h1 : 2 * #X < t) (h3 : 3 * #(X - X) + t < 6 * #X) :
    ∃ h2 : 2 ∣ t, ∃ r : ZMod 2, ∀ x ∈ X, ZMod.castHom h2 (ZMod 2) x = r := by
  obtain ⟨H, hidx, hH⟩ := kneser_index_two X hX h1 h3
  have h2 : 2 ∣ t := by
    have := AddSubgroup.card_mul_index H
    rw [hidx, Nat.card_zmod] at this
    exact ⟨Nat.card H, by omega⟩
  refine ⟨h2, ZMod.castHom h2 (ZMod 2) hX.choose, fun x hx => ?_⟩
  by_contra hne
  have hmem : ∀ y ∈ X, y - hX.choose ∈ H := fun y hy => by
    have : y - hX.choose ∈ ((X - X : Finset (ZMod t)) : Set (ZMod t)) :=
      mem_coe.2 (mem_sub.2 ⟨y, hy, _, hX.choose_spec, rfl⟩)
    rwa [hH] at this
  set φ := ZMod.castHom h2 (ZMod 2) with hφ
  set d := x - hX.choose with hd
  have hd1 : φ d = 1 := by
    have : φ d ≠ 0 := by
      rw [hd, map_sub]; intro h; exact hne (sub_eq_zero.1 h)
    revert this; generalize φ d = u; revert u; decide
  have hev : ∀ z : ZMod t, φ z = 0 → z ∈ H := by
    intro z hz
    have hv : (z.val : ZMod 2) = 0 := by
      rw [hφ, ZMod.castHom_apply, ZMod.cast_eq_val] at hz; exact hz
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
    have : z = (k : ZMod t) + (k : ZMod t) := by
      rw [← ZMod.natCast_zmod_val z, hk]; push_cast; ring
    rw [this]
    exact AddSubgroup.add_self_mem_of_index_two hidx _
  have htop : H = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hdH : d ∈ H := hmem x hx
    have : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
    rcases this (φ z) with h | h
    · exact hev z h
    · have : z - d ∈ H := hev _ (by rw [map_sub, h, hd1]; decide)
      simpa using H.add_mem this hdH
  rw [htop, AddSubgroup.index_top] at hidx
  omega

end TuriMath.CameronErdos.Lemmas
