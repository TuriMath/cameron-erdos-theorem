import Mathlib
import Theorems.CameronErdos.Lemmas.Prop7.Popular

/-!
# Cameron–Erdős, Lemma 5C (2): the Lev–Łuczak–Schoen lemma (Euler)

Green, arXiv:math/0304058, Lemma 10 (quoted from Lev–Łuczak–Schoen without proof; here is a short
counting proof).  If `S` has at most `2|S| - c` popular differences (level `K`), then all but
`c/4` elements of `S` form a set `X` with `X - X ⊆ D(S, K)`.
-/

namespace TuriMath.CameronErdos.Lemmas.Prop7

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **Lemma 10** (Lev–Łuczak–Schoen).  `U` contains all differences of `S`; at most `K * #U ≤ c²/32`
pairs of `S` have an unpopular difference; and `32 K ≤ c`. -/
theorem lemma10 {S U : Finset G} {K c : ℝ} (hK : 0 < K) (hc : 32 * K ≤ c)
    (hU : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ U) (hKU : K * #U ≤ c ^ 2 / 32)
    (hP : (#(pop S K) : ℝ) ≤ 2 * #S - c) :
    ∃ X ⊆ S, (#S : ℝ) - c / 4 ≤ #X ∧ ∀ a ∈ X, ∀ b ∈ X, a - b ∈ pop S K := by
  classical
  have hc0 : 0 < c := by linarith
  have hbad := (card_bad_le (S := S) hK hU).trans hKU
  have hhigh := card_highdeg_mul_le (S := S) (fun a b => a - b ∉ pop S K) hbad (r := c / 8) (by positivity)
  set deg : G → ℝ := fun a => (#(S.filter fun b => a - b ∉ pop S K) : ℝ) with hdeg
  set X := S.filter (fun a => deg a < c / 8) with hX
  have hXS : X ⊆ S := filter_subset _ _
  have hcard : (#S : ℝ) - c / 4 ≤ #X := by
    have h1 : #X + #(S.filter fun a => ¬ deg a < c / 8) = #S := by
      rw [hX]; exact Finset.card_filter_add_card_filter_not (fun a => deg a < c / 8)
    have h2 : (#(S.filter fun a => ¬ deg a < c / 8) : ℝ) ≤ c / 4 := by
      have : (#(S.filter fun a => c / 8 ≤ deg a) : ℝ) * (c / 8) ≤ c ^ 2 / 32 := hhigh.trans (by linarith)
      have h3 : (#(S.filter fun a => c / 8 ≤ deg a) : ℝ) ≤ c / 4 := by
        by_contra h
        push_neg at h
        nlinarith
      simpa [not_lt] using h3
    have h1' : (#X : ℝ) + #(S.filter fun a => ¬ deg a < c / 8) = #S := by exact_mod_cast h1
    linarith
  refine ⟨X, hXS, hcard, ?_⟩
  -- neighbourhood size
  have hnb : ∀ a ∈ X, (#S : ℝ) - c / 8 < #(S.filter fun x => a - x ∈ pop S K) := by
    intro a ha
    have h1 := (mem_filter.1 ha).2
    have h2 : #(S.filter fun x => a - x ∈ pop S K) + #(S.filter fun x => a - x ∉ pop S K) = #S :=
      Finset.card_filter_add_card_filter_not _
    have h2' : (#(S.filter fun x => a - x ∈ pop S K) : ℝ) + #(S.filter fun x => a - x ∉ pop S K) = #S := by
      exact_mod_cast h2
    simp only [hdeg] at h1
    linarith
  intro a ha b hb
  by_contra hab
  have hrep : (rep S (a - b) : ℝ) < K := by
    have := hab; rw [mem_pop hK] at this; exact not_le.1 this
  set Na := S.filter (fun x => a - x ∈ pop S K) with hNa
  set Nb := S.filter (fun x => b - x ∈ pop S K) with hNb
  set Ua := Na.image (fun x => a - x) with hUa
  set Vb := Nb.image (fun x => b - x) with hVb
  have hUa_card : #Ua = #Na := Finset.card_image_of_injective _ (sub_right_injective)
  have hVb_card : #Vb = #Nb := Finset.card_image_of_injective _ (sub_right_injective)
  have hUa_sub : Ua ⊆ pop S K := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    exact (mem_filter.1 hx).2
  have hVb_sub : Vb ⊆ pop S K := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    exact (mem_filter.1 hx).2
  have hinter : #(Ua ∩ Vb) ≤ rep S (a - b) := by
    unfold rep
    refine Finset.card_le_card_of_injOn (fun z => (a - z, b - z)) ?_ ?_
    · intro z hz
      have hz' : z ∈ Ua ∧ z ∈ Vb := mem_inter.1 hz
      obtain ⟨x, hx, hxz⟩ := mem_image.1 hz'.1
      obtain ⟨y, hy, hyz⟩ := mem_image.1 hz'.2
      simp only [coe_filter, mem_product, Set.mem_setOf_eq]
      have e1 : a - z = x := by rw [← hxz]; abel
      have e2 : b - z = y := by rw [← hyz]; abel
      rw [e1, e2]
      refine ⟨⟨(mem_filter.1 hx).1, (mem_filter.1 hy).1⟩, ?_⟩
      have h' : a - x = b - y := hxz.trans hyz.symm
      exact (sub_eq_sub_iff_sub_eq_sub.1 h').symm
    · intro z _ w _ h
      simp only [Prod.mk.injEq] at h
      exact sub_right_injective h.1
  have hunion : #Ua + #Vb - #(Ua ∩ Vb) ≤ #(pop S K) := by
    have := Finset.card_union_add_card_inter Ua Vb
    have h2 := card_le_card (union_subset hUa_sub hVb_sub)
    omega
  have hnbA := hnb a ha
  have hnbB := hnb b hb
  have hu : (#Ua : ℝ) + #Vb - #(Ua ∩ Vb) ≤ #(pop S K) := by
    have : ((#Ua + #Vb - #(Ua ∩ Vb) : ℕ) : ℝ) ≤ #(pop S K) := by exact_mod_cast hunion
    have hle : #(Ua ∩ Vb) ≤ #Ua + #Vb := by
      have := card_le_card (inter_subset_left (s₁ := Ua) (s₂ := Vb)); omega
    rw [Nat.cast_sub hle] at this; push_cast at this; linarith
  have hi' : (#(Ua ∩ Vb) : ℝ) ≤ rep S (a - b) := by exact_mod_cast hinter
  rw [hUa_card] at hu
  rw [hVb_card] at hu
  linarith
