module

public import ECI.ThmA

@[expose] public section

/-!
# Doubling: `M(2m) ≥ 2^m M(m)`, its iterated form, and the exact-value corollary

Replace each point `i` by a pair `(i, b)`, `b : Bool`. For a permutation `σ` of the points and a
bit vector `x`, the permutation `L σ x` sends `(i, b)` to `(σ i, b xor x i)`. If `F` is ECI, then
`{L σ x : σ ∈ F, x}` is ECI with `2^m |F|` members: for `σ ≠ π` the quotient projects onto
`σ⁻¹ π`, and a cycle of the quotient lies over a cycle of `σ⁻¹ π` whose length divides its own; for
`σ = π` and `x ≠ y` the quotient swaps the two points over some `i`.

`doubling_pow` iterates this `r` times; `exact_of_odd_part` combines it with Theorem 1
(`thmA_card`).
-/

open Equiv Function Finset

set_option linter.unusedSectionVars false

namespace ECI
/-- If `h` semiconjugates `f` to `g` and `g` has an even cycle at `h x`, then `f` has an even cycle
at `x`. -/
lemma even_of_semiconj {α β : Type*} (f : α → α) (g : β → β) (h : α → β) (hs : Semiconj h f g)
    (x : α) (he : Even (minimalPeriod g (h x))) : Even (minimalPeriod f x) := by
  have hp : IsPeriodicPt f (minimalPeriod f x) x := isPeriodicPt_minimalPeriod f x
  have hq : IsPeriodicPt g (minimalPeriod f x) (h x) := hp.map hs
  exact (hq.minimalPeriod_dvd).even he

section Lift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The lift `(i, b) ↦ (σ i, b xor x i)`. -/
def L (σ : Perm ι) (x : ι → Bool) : Perm (ι × Bool) where
  toFun q := (σ q.1, xor q.2 (x q.1))
  invFun q := (σ⁻¹ q.1, xor q.2 (x (σ⁻¹ q.1)))
  left_inv q := by
    rcases q with ⟨i, b⟩
    simp
  right_inv q := by
    rcases q with ⟨i, b⟩
    simp

@[simp] lemma L_apply (σ : Perm ι) (x : ι → Bool) (i : ι) (b : Bool) :
    L σ x (i, b) = (σ i, xor b (x i)) := rfl

lemma L_injective : Injective (fun p : Perm ι × (ι → Bool) => L p.1 p.2) := by
  rintro ⟨σ, x⟩ ⟨π, y⟩ h
  have h' : ∀ i, L σ x (i, false) = L π y (i, false) := fun i => by
    simpa using congrArg (fun f : Perm (ι × Bool) => f (i, false)) h
  simp only [L_apply, Prod.mk.injEq, Bool.false_xor] at h'
  have h1 : σ = π := Equiv.ext fun i => (h' i).1
  have h2 : x = y := funext fun i => (h' i).2
  rw [h1, h2]

lemma L_quot (σ π : Perm ι) (x y : ι → Bool) :
    (L σ x)⁻¹ * L π y = L (σ⁻¹ * π) (fun i => xor (y i) (x ((σ⁻¹ * π) i))) := by
  rw [inv_mul_eq_iff_eq_mul]
  ext ⟨i, b⟩ <;> simp

lemma L_semiconj (g : Perm ι) (z : ι → Bool) : Semiconj Prod.fst (L g z) g := by
  intro q; rfl

/-- **Doubling** on `ι × Bool`. -/
theorem doubling_prod (F : Finset (Perm ι)) (hF : IsECI F) :
    ∃ G : Finset (Perm (ι × Bool)), IsECI G ∧ G.card = 2 ^ Fintype.card ι * F.card := by
  refine ⟨(F ×ˢ (univ : Finset (ι → Bool))).image (fun p => L p.1 p.2), ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨⟨σ, x⟩, hσ, rfl⟩ := mem_image.1 ha
    obtain ⟨⟨π, y⟩, hπ, rfl⟩ := mem_image.1 hb
    simp only [mem_product, mem_univ, and_true] at hσ hπ
    rw [L_quot]
    by_cases hσπ : σ = π
    · subst hσπ
      have hxy : x ≠ y := by
        rintro rfl; exact hab rfl
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra hc; push Not at hc; exact hxy (funext hc)
      refine ⟨(i, false), ?_⟩
      have hz : xor (y i) (x i) = true := by
        revert hi; cases x i <;> cases y i <;> simp
      rw [inv_mul_cancel]
      apply Nat.even_iff.2
      have h2 : minimalPeriod (⇑(L 1 fun j => xor (y j) (x ((1 : Perm ι) j)))) (i, false) = 2 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        apply minimalPeriod_eq_prime
        · show (⇑(L 1 fun j => xor (y j) (x ((1 : Perm ι) j))))^[2] (i, false) = (i, false)
          simp [hz]
        · intro hfix
          have := congrArg Prod.snd hfix
          simp [hz] at this
      rw [h2]
    · obtain ⟨i, hi⟩ := hF σ hσ π hπ hσπ
      exact ⟨(i, false), even_of_semiconj _ _ Prod.fst (L_semiconj _ _) _ hi⟩
  · rw [card_image_of_injective _ L_injective, card_product, card_univ, Fintype.card_fun,
      Fintype.card_bool, mul_comm]

end Lift

/-- ECI is preserved by transporting along an equivalence. -/
lemma isECI_permCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (F : Finset (Perm α)) (hF : IsECI F) :
    IsECI (F.image e.permCongr) ∧ (F.image e.permCongr).card = F.card := by
  refine ⟨?_, card_image_of_injective _ e.permCongr.injective⟩
  intro a ha b hb hab
  obtain ⟨a, ha0, rfl⟩ := mem_image.1 ha
  obtain ⟨b, hb0, rfl⟩ := mem_image.1 hb
  have hinv : ∀ z, (e.permCongr a).symm z = e (a.symm (e.symm z)) := fun z => by
    apply (e.permCongr a).injective; simp [Equiv.permCongr_apply]
  have hab' : a ≠ b := by rintro rfl; exact hab rfl
  obtain ⟨x, hx⟩ := hF a ha0 b hb0 hab'
  refine ⟨e x, even_of_semiconj _ _ e.symm ?_ _ (by simpa using hx)⟩
  intro y
  simp [Equiv.permCongr_apply, hinv]

/-- **Doubling** (Theorem 2 of the note): an ECI family in `Sₘ` gives one in `S_{2m}` with `2^m`
times as many members. -/
theorem doubling (m n : ℕ) (hn : n = 2 * m) (F : Finset (Perm (Fin m))) (hF : IsECI F) :
    ∃ G : Finset (Perm (Fin n)), IsECI G ∧ G.card = 2 ^ m * F.card := by
  subst hn
  obtain ⟨G, hG, hc⟩ := doubling_prod F hF
  let e : Fin m × Bool ≃ Fin (2 * m) :=
    ((Equiv.refl (Fin m)).prodCongr finTwoEquiv.symm).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2)))
  obtain ⟨h1, h2⟩ := isECI_permCongr e G hG
  exact ⟨_, h1, by rw [h2, hc, Fintype.card_fin]⟩

/-- **Theorem 2, general form.** For every `r` and every ECI family `F ⊆ S_d` there is an ECI
family `G ⊆ S_n`, `n = 2^r d`, with `|G| = 2^(n-d) |F|`. -/
theorem doubling_pow (r d n : ℕ) (hn : n = 2 ^ r * d) (F : Finset (Perm (Fin d)))
    (hF : IsECI F) :
    ∃ G : Finset (Perm (Fin n)), IsECI G ∧ G.card = 2 ^ (n - d) * F.card := by
  induction r generalizing n with
  | zero =>
    obtain rfl : n = d := by simpa using hn
    exact ⟨F, hF, by simp⟩
  | succ r ih =>
    set m := 2 ^ r * d with hm
    have h2 : n = 2 * m := by rw [hn, hm, pow_succ]; ring
    obtain ⟨G, hG, hc⟩ := ih m rfl
    obtain ⟨H, hH, hc'⟩ := doubling m n h2 G hG
    refine ⟨H, hH, ?_⟩
    have hle : d ≤ m := Nat.le_mul_of_pos_left d (Nat.two_pow_pos r)
    have he : n - d = m + (m - d) := by omega
    rw [hc', hc, he, pow_add, mul_assoc]

/-- An odd number `d ≥ 3` times a power of `2` is not a power of `2`. -/
lemma not_two_pow_of_odd_part {d : ℕ} (hd : Odd d) (h3 : 3 ≤ d) (r : ℕ) :
    ∀ k, 2 ^ r * d ≠ 2 ^ k := by
  intro k hk
  have hdvd : d ∣ 2 ^ k := ⟨2 ^ r, by rw [← hk, mul_comm]⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  rcases j with _ | j
  · simp at hj; omega
  · rw [hj] at hd
    exact (Nat.not_even_iff_odd.2 hd) (Nat.even_pow.2 ⟨even_two, by omega⟩)

/-- **Corollary 3, general form.** If `d ≥ 3` is odd and `S_d` contains an ECI family with
`2^(d-2)` members, then for every `r`, with `n = 2^r d`, `S_n` contains an ECI family with
`2^(n-2)` members and every ECI family in `S_n` has at most `2^(n-2)` members. -/
theorem exact_of_odd_part (r d n : ℕ) (hn : n = 2 ^ r * d) (hd : Odd d) (h3 : 3 ≤ d)
    (F : Finset (Perm (Fin d))) (hF : IsECI F) (hc : F.card = 2 ^ (d - 2)) :
    (∃ G : Finset (Perm (Fin n)), IsECI G ∧ G.card = 2 ^ (n - 2)) ∧
      ∀ G : Finset (Perm (Fin n)), IsECI G → G.card ≤ 2 ^ (n - 2) := by
  have hle : d ≤ n := hn ▸ Nat.le_mul_of_pos_left d (Nat.two_pow_pos r)
  refine ⟨?_, fun G hG => ?_⟩
  · obtain ⟨G, hG, hGc⟩ := doubling_pow r d n hn F hF
    refine ⟨G, hG, ?_⟩
    rw [hGc, hc, ← pow_add]
    congr 1; omega
  · exact thmA_card n (by omega) (hn ▸ not_two_pow_of_odd_part hd h3 r) G hG

end ECI
