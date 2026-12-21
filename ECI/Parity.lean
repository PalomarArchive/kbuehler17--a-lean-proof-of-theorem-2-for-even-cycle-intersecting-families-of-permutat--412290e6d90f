module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow
public import Mathlib.RingTheory.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Parity reduction: `M(n) = 2 M_A(n)`

Families are `Finset (Perm ι)`; a family is ECI if `a⁻¹ b` has a cycle of even length for all
distinct members. `M(n) = 2 M_A(n)` is stated as two facts: every ECI family `F` has an ECI
family `E` of even permutations with `|F| ≤ 2 |E|`, and every ECI family `E` of even permutations
gives an ECI family of size `2 |E|` (for `n ≥ 2`).
-/

open Equiv Function Finset

set_option linter.unusedSectionVars false

namespace ECI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `F` is even-cycle-intersecting. -/
def IsECI (F : Finset (Perm ι)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x)

/-- Conjugation preserves cycle lengths. -/
lemma minimalPeriod_conj (t g : Perm ι) (x : ι) :
    minimalPeriod (⇑(t * g * t⁻¹)) (t x) = minimalPeriod (⇑g) x := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro k
  simp only [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow, conj_pow, Perm.mul_apply,
    EmbeddingLike.apply_eq_iff_eq]
  rw [show t⁻¹ (t x) = x from t.symm_apply_apply x]

lemma exists_even_conj (t g : Perm ι) (h : ∃ x, Even (minimalPeriod (⇑g) x)) :
    ∃ x, Even (minimalPeriod (⇑(t * g * t⁻¹)) x) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨t x, by rwa [minimalPeriod_conj]⟩

/-- A permutation all of whose cycles are odd is even. -/
lemma sign_eq_one_of_odd_periods (g : Perm ι) (h : ∀ x, ¬ Even (minimalPeriod (⇑g) x)) :
    Perm.sign g = 1 := by
  set m := ∏ x, minimalPeriod (⇑g) x
  have hm : Odd m := by
    refine Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one ?_
    exact fun x _ => Nat.not_even_iff_odd.1 (h x)
  have hgm : g ^ m = 1 := by
    ext x
    have : IsPeriodicPt (⇑g) m x := isPeriodicPt_iff_minimalPeriod_dvd.2
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ x))
    simpa [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow] using this
  have := congrArg Perm.sign hgm
  rw [map_pow, map_one] at this
  rcases Int.units_eq_one_or (Perm.sign g) with h1 | h1
  · exact h1
  · rw [h1, hm.neg_one_pow] at this
    exact absurd this (by decide)

/-- Every odd permutation has a cycle of even length. -/
lemma exists_even_of_sign (g : Perm ι) (hg : Perm.sign g = -1) :
    ∃ x, Even (minimalPeriod (⇑g) x) := by
  by_contra h
  rw [sign_eq_one_of_odd_periods g fun x hx => h ⟨x, hx⟩] at hg
  exact absurd hg (by decide)

/-- **Doubling.** If `E` is an ECI family of even permutations and `t` is a transposition,
`E ∪ E t` is ECI of size `2 |E|`. -/
theorem double (E : Finset (Perm ι)) (hE : IsECI E) (hA : ∀ a ∈ E, Perm.sign a = 1)
    {i j : ι} (hij : i ≠ j) :
    IsECI (E ∪ E.map (mulRightEmbedding (swap i j))) ∧
      (E ∪ E.map (mulRightEmbedding (swap i j))).card = 2 * E.card := by
  set t := swap i j
  have ht : Perm.sign t = -1 := Perm.sign_swap hij
  have hdisj : Disjoint E (E.map (mulRightEmbedding t)) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha'
    have h1 := hA _ ha
    rw [mulRightEmbedding_apply, map_mul, hA b hb, ht] at h1
    exact absurd h1 (by decide)
  refine ⟨?_, by rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]; ring⟩
  intro a ha b hb hab
  -- signs of members
  have hs : ∀ c ∈ E ∪ E.map (mulRightEmbedding t),
      (c ∈ E ∧ Perm.sign c = 1) ∨ (∃ d ∈ E, c = d * t ∧ Perm.sign c = -1) := by
    intro c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · exact Or.inl ⟨hc, hA c hc⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_map.1 hc
      refine Or.inr ⟨d, hd, rfl, ?_⟩
      rw [mulRightEmbedding_apply, map_mul, hA d hd, ht, one_mul]
  rcases hs a ha with ⟨ha', sa⟩ | ⟨a', ha', rfl, sa⟩ <;>
    rcases hs b hb with ⟨hb', sb⟩ | ⟨b', hb', rfl, sb⟩
  · exact hE a ha' b hb' hab
  · exact exists_even_of_sign _ (by rw [map_mul, map_inv, sa, sb]; decide)
  · exact exists_even_of_sign _ (by rw [map_mul, map_inv, sa, sb]; decide)
  · have hne : a' ≠ b' := fun h => hab (by rw [h])
    have := exists_even_conj t⁻¹ _ (hE a' ha' b' hb' hne)
    simpa [mul_inv_rev, mul_assoc] using this

/-- **Halving.** Every ECI family `F` (with `n ≥ 2`) has an ECI family `E` of even permutations
with `|F| ≤ 2 |E|`. -/
theorem halve (F : Finset (Perm ι)) (hF : IsECI F) {i j : ι} (hij : i ≠ j) :
    ∃ E : Finset (Perm ι), IsECI E ∧ (∀ a ∈ E, Perm.sign a = 1) ∧ F.card ≤ 2 * E.card := by
  set t := swap i j
  have ht : Perm.sign t = -1 := Perm.sign_swap hij
  set E1 := F.filter (fun a => Perm.sign a = 1)
  set F2 := F.filter (fun a => ¬ Perm.sign a = 1)
  set E2 := F2.map (mulRightEmbedding t)
  have hE1 : IsECI E1 := fun a ha b hb hab =>
    hF a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab
  have hA1 : ∀ a ∈ E1, Perm.sign a = 1 := fun a ha => (Finset.mem_filter.1 ha).2
  have hE2 : IsECI E2 := by
    intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
    have hne : a' ≠ b' := fun h => hab (by rw [h])
    have := exists_even_conj t⁻¹ _
      (hF a' (Finset.mem_filter.1 ha').1 b' (Finset.mem_filter.1 hb').1 hne)
    simpa [mul_inv_rev, mul_assoc] using this
  have hA2 : ∀ a ∈ E2, Perm.sign a = 1 := by
    intro a ha
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
    have h2 := (Finset.mem_filter.1 ha').2
    rw [mulRightEmbedding_apply, map_mul, ht]
    rcases Int.units_eq_one_or (Perm.sign a') with h | h
    · exact absurd h h2
    · rw [h]; decide
  have hcard : F.card = E1.card + E2.card := by
    rw [Finset.card_map, Finset.card_filter_add_card_filter_not]
  by_cases h : E2.card ≤ E1.card
  · exact ⟨E1, hE1, hA1, by omega⟩
  · exact ⟨E2, hE2, hA2, by omega⟩

end ECI
