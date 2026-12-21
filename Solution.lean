module

public import ECI.Doubling

@[expose] public section

/-!
# Even-cycle-intersecting families of permutations: doubling (Theorem 2) and Corollary 3

A family of permutations of `Fin n` is even-cycle-intersecting if the quotient `a⁻¹ b` of any two
distinct members has a cycle of even length; a point with even least period gives such a cycle.
Theorem 2 doubles such a family from `S_m` to `S_{2m}`, and iterates to `S_{2^r d}`.
Corollary 3 combines this with Theorem 1 (the bound `2^(n-2)` for `n` not a power of two).
-/

open Equiv Function Finset
noncomputable section

namespace ECIRegistration

/-- **Theorem 2, first sentence.** An even-cycle-intersecting family in `S_m` gives one in
`S_{2m}` with `2^m` times as many members; hence `M(2m) ≥ 2^m M(m)`. -/
theorem theorem2 (m : ℕ) (F : Finset (Perm (Fin m)))
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x)) :
    ∃ G : Finset (Perm (Fin (2 * m))),
      (∀ a ∈ G, ∀ b ∈ G, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x)) ∧
      G.card = 2 ^ m * F.card := by
  exact ECI.doubling m (2 * m) rfl F hF

/-- **Theorem 2, second sentence.** For `n = 2^r d`, an even-cycle-intersecting family in `S_d`
gives one in `S_n` with `2^(n-d)` times as many members; hence `M(n) ≥ 2^(n-d) M(d)`. -/
theorem theorem2_iterated (r d : ℕ) (F : Finset (Perm (Fin d)))
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x)) :
    ∃ G : Finset (Perm (Fin (2 ^ r * d))),
      (∀ a ∈ G, ∀ b ∈ G, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x)) ∧
      G.card = 2 ^ (2 ^ r * d - d) * F.card := by
  exact ECI.doubling_pow r d _ rfl F hF

/-- **Corollary 3.** Let `d ≥ 3` be odd and `n = 2^r d`. If `S_d` has an even-cycle-intersecting
family with `2^(d-2)` members, then `S_n` has one with `2^(n-2)` members, and every
even-cycle-intersecting family in `S_n` has at most `2^(n-2)` members; that is, `M(n) = 2^(n-2)`. -/
theorem corollary3 (r d : ℕ) (hd : Odd d) (h3 : 3 ≤ d) (F : Finset (Perm (Fin d)))
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x))
    (hc : F.card = 2 ^ (d - 2)) :
    (∃ G : Finset (Perm (Fin (2 ^ r * d))),
      (∀ a ∈ G, ∀ b ∈ G, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x)) ∧
      G.card = 2 ^ (2 ^ r * d - 2)) ∧
    ∀ G : Finset (Perm (Fin (2 ^ r * d))),
      (∀ a ∈ G, ∀ b ∈ G, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x)) →
      G.card ≤ 2 ^ (2 ^ r * d - 2) := by
  exact ECI.exact_of_odd_part r d _ rfl hd h3 F hF hc

end ECIRegistration
