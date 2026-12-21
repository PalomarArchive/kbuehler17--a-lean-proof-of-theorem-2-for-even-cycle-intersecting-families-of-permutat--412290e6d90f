module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow
public import Mathlib.RingTheory.ZMod
public import Mathlib.Tactic.ReduceModChar
import all Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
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
public import ECI.Parity

@[expose] public section

open Equiv Function Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace ECI.ThmA

open ECI

variable {K : Type*} [Field K] [DecidableEq K] {m : ℕ}

/-- Toggle membership of `k`. -/
def tog (k : Fin m) (T : Finset (Fin m)) : Finset (Fin m) :=
  if k ∈ T then T.erase k else insert k T

lemma mem_tog {k j : Fin m} {T : Finset (Fin m)} :
    j ∈ tog k T ↔ (j = k ∧ k ∉ T) ∨ (j ≠ k ∧ j ∈ T) := by
  unfold tog; split_ifs with h <;> simp [Finset.mem_erase, Finset.mem_insert] <;>
    by_cases hj : j = k <;> simp_all

@[simp] lemma tog_tog (k : Fin m) (T : Finset (Fin m)) : tog k (tog k T) = T := by
  ext j; simp only [mem_tog]; by_cases hj : j = k <;> simp_all

lemma tog_comm (k l : Fin m) (T : Finset (Fin m)) : tog k (tog l T) = tog l (tog k T) := by
  ext j; simp only [mem_tog]; by_cases hj : j = k <;> by_cases hl : j = l <;> by_cases hkl : k = l <;>
    simp_all

lemma filter_tog (p : Fin m → Prop) [DecidablePred p] (k : Fin m) (T : Finset (Fin m)) :
    (tog k T).filter p = if p k then tog k (T.filter p) else T.filter p := by
  ext j; split_ifs with h <;> simp only [mem_filter, mem_tog] <;> by_cases hj : j = k <;> simp_all

lemma card_tog (k : Fin m) (T : Finset (Fin m)) :
    (tog k T).card = if k ∈ T then T.card - 1 else T.card + 1 := by
  unfold tog; split_ifs with h
  · exact Finset.card_erase_of_mem h
  · exact Finset.card_insert_of_notMem h

lemma neg_one_pow_card_tog (k : Fin m) (T : Finset (Fin m)) :
    (-1 : K) ^ (tog k T).card = - (-1) ^ T.card := by
  rw [card_tog]; split_ifs with h
  · have : 1 ≤ T.card := Finset.card_pos.2 ⟨k, h⟩
    obtain ⟨c, hc⟩ : ∃ c, T.card = c + 1 := ⟨T.card - 1, by omega⟩
    rw [hc]; simp [pow_succ]
  · simp [pow_succ]

/-- `(-1)^{#{j ∈ T, j < k}}`. -/
def ltS (k : Fin m) (T : Finset (Fin m)) : K := (-1) ^ (T.filter (· < k)).card
/-- `(-1)^{#{j ∈ T, k < j}}`. -/
def gtS (k : Fin m) (T : Finset (Fin m)) : K := (-1) ^ (T.filter (k < ·)).card
/-- weight. -/
def wt (q : Fin m → K) (k : Fin m) (T : Finset (Fin m)) : K := if k ∈ T then 1 else q k

lemma ltS_tog (k l : Fin m) (T : Finset (Fin m)) :
    (ltS l (tog k T) : K) = (if k < l then -1 else 1) * ltS l T := by
  unfold ltS; rw [filter_tog]; split_ifs with h
  · rw [neg_one_pow_card_tog]; ring
  · ring

lemma gtS_tog (k l : Fin m) (T : Finset (Fin m)) :
    (gtS l (tog k T) : K) = (if l < k then -1 else 1) * gtS l T := by
  unfold gtS; rw [filter_tog]; split_ifs with h
  · rw [neg_one_pow_card_tog]; ring
  · ring

lemma ltS_sq (k : Fin m) (T : Finset (Fin m)) : (ltS k T : K) * ltS k T = 1 := by
  unfold ltS; rw [← pow_add, ← two_mul, pow_mul]; simp

lemma wt_tog_ne (q : Fin m → K) {k l : Fin m} (h : k ≠ l) (T : Finset (Fin m)) :
    wt q l (tog k T) = wt q l T := by
  unfold wt; simp only [mem_tog]; simp [Ne.symm h]

lemma wt_mul_tog (q : Fin m → K) (k : Fin m) (T : Finset (Fin m)) :
    wt q k T * wt q k (tog k T) = q k := by
  unfold wt; simp only [mem_tog]; by_cases h : k ∈ T <;> simp [h]

abbrev V2 (K : Type*) (m : ℕ) := Finset (Fin m) → K

/-- Weighted toggle operator. -/
def wop (c : Finset (Fin m) → K) (k : Fin m) : Module.End K (V2 K m) where
  toFun f T := c T * f (tog k T)
  map_add' f g := by ext T; simp [mul_add]
  map_smul' a f := by ext T; simp; ring

@[simp] lemma wop_apply (c : Finset (Fin m) → K) (k : Fin m) (f : V2 K m) (T : Finset (Fin m)) :
    wop c k f T = c T * f (tog k T) := rfl

/-- Clifford generators (zero when `q k = 0`). -/
def Γ (q : Fin m → K) (k : Fin m) : Module.End K (V2 K m) :=
  wop (fun T => if q k = 0 then 0 else ltS k T * wt q k T) k

/-- Right multiplications. -/
def D (q : Fin m → K) (k : Fin m) : Module.End K (V2 K m) :=
  wop (fun T => gtS k T * wt q k T) k

lemma Γ_sq (q : Fin m → K) (k : Fin m) : Γ q k * Γ q k = q k • (1 : Module.End K (V2 K m)) := by
  refine LinearMap.ext fun f => funext fun T => ?_
  simp only [Γ, mul_apply_eq_comp, wop_apply, tog_tog, LinearMap.smul_apply,
    one_apply_eq_self, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · simp [h]
  · have h1 := ltS_tog (K := K) k k T
    have h2 := wt_mul_tog q k T
    simp only [lt_irrefl, ite_false, one_mul] at h1
    rw [h1, ← h2]
    have := ltS_sq (K := K) k T
    linear_combination (wt q k T * wt q k (tog k T) * f T) * this

lemma Γ_anti (q : Fin m → K) {k l : Fin m} (hkl : k ≠ l) :
    Γ q k * Γ q l = - (Γ q l * Γ q k) := by
  refine LinearMap.ext fun f => funext fun T => ?_
  simp only [Γ, mul_apply_eq_comp, wop_apply, LinearMap.neg_apply, Pi.neg_apply]
  rw [tog_comm l k, ltS_tog, ltS_tog, wt_tog_ne q hkl, wt_tog_ne q (Ne.symm hkl)]
  rcases lt_or_gt_of_ne hkl with h | h
  · simp only [h, not_lt_of_gt h, ite_true, ite_false]
    split_ifs <;> ring
  · simp only [h, not_lt_of_gt h, ite_true, ite_false]
    split_ifs <;> ring


lemma Γ_D_comm (q : Fin m → K) (k j : Fin m) : Γ q k * D q j = D q j * Γ q k := by
  refine LinearMap.ext fun f => funext fun T => ?_
  simp only [Γ, D, mul_apply_eq_comp, wop_apply]
  rw [tog_comm j k]
  by_cases hkj : k = j
  · subst hkj
    have h1 := ltS_tog (K := K) k k T
    have h2 := gtS_tog (K := K) k k T
    simp only [lt_irrefl, ite_false, one_mul] at h1 h2
    rw [h1, h2]; split_ifs <;> ring
  · rw [gtS_tog, ltS_tog, wt_tog_ne q hkj, wt_tog_ne q (Ne.symm hkj)]
    split_ifs <;> ring

/-- Basis vector `z_T`. -/
def z (T : Finset (Fin m)) : V2 K m := Pi.single T 1

lemma tog_eq_iff {j : Fin m} {T T' : Finset (Fin m)} : tog j T' = T ↔ T' = tog j T := by
  constructor <;> rintro rfl <;> simp

lemma D_z (q : Fin m → K) (j : Fin m) (T : Finset (Fin m)) (hT : ∀ x ∈ T, x < j) :
    D q j (z T) = z (insert j T) := by
  have hj : j ∉ T := fun h => lt_irrefl _ (hT j h)
  have hins : tog j T = insert j T := by simp [tog, hj]
  funext T'
  simp only [D, wop_apply, z, Pi.single_apply, tog_eq_iff, hins]
  split_ifs with h
  · subst h
    have : (insert j T).filter (j < ·) = ∅ := by
      ext x; simp only [mem_filter, mem_insert, Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | hx)
      · exact lt_irrefl _
      · exact fun h => lt_asymm h (hT x hx)
    simp [gtS, wt, this]
  · simp

lemma eq_zero_of_comm (q : Fin m → K) (A : Module.End K (V2 K m))
    (hA : ∀ j, Commute A (D q j)) (h0 : A (z ∅) = 0) : A = 0 := by
  have hz : ∀ T, A (z T) = 0 := by
    intro T
    induction T using Finset.induction_on_max with
    | empty => exact h0
    | insert a s hs ih =>
      rw [← D_z q a s hs, ← mul_apply_eq_comp, (hA a).eq, mul_apply_eq_comp, ih, map_zero]
  refine LinearMap.pi_ext fun T x => ?_
  have : (Pi.single T x : V2 K m) = x • z T := by
    funext T'; simp [z, Pi.single_apply]
  rw [this, map_smul, hz, smul_zero, LinearMap.zero_apply]


/-- Vectors supported on subsets `T` of `N = {q ≠ 0}` with `|T| ≡ e (mod 2)`. -/
def Vp (q : Fin m → K) (e : ZMod 2) : Submodule K (V2 K m) where
  carrier := {f | ∀ T, f T ≠ 0 → (∀ x ∈ T, q x ≠ 0) ∧ (T.card : ZMod 2) = e}
  zero_mem' := fun T h => absurd rfl h
  add_mem' := by
    intro f g hf hg T h
    by_cases h1 : f T = 0
    · exact hg T (by simpa [h1] using h)
    · exact hf T h1
  smul_mem' := by
    intro a f hf T h
    exact hf T (by intro h'; apply h; simp [h'])

lemma card_tog_zmod (k : Fin m) (T : Finset (Fin m)) :
    ((tog k T).card : ZMod 2) = T.card + 1 := by
  rw [card_tog]; split_ifs with h
  · have : 1 ≤ T.card := Finset.card_pos.2 ⟨k, h⟩
    obtain ⟨c, hc⟩ : ∃ c, T.card = c + 1 := ⟨T.card - 1, by omega⟩
    rw [hc]; push_cast; ring_nf; reduce_mod_char
  · push_cast; ring

lemma Γ_mem (q : Fin m → K) (k : Fin m) {e : ZMod 2} {f : V2 K m} (hf : f ∈ Vp q e) :
    Γ q k f ∈ Vp q (e + 1) := by
  intro T hT
  simp only [Γ, wop_apply] at hT
  by_cases hq : q k = 0
  · simp [hq] at hT
  have hf' : f (tog k T) ≠ 0 := by intro h; apply hT; simp [h]
  obtain ⟨h1, h2⟩ := hf _ hf'
  refine ⟨fun x hx => ?_, ?_⟩
  · by_cases hxk : x = k
    · rw [hxk]; exact hq
    · exact h1 x (mem_tog.2 (Or.inr ⟨hxk, hx⟩))
  · rw [← h2, card_tog_zmod]; ring_nf; reduce_mod_char

lemma z_empty_mem (q : Fin m → K) : (z ∅ : V2 K m) ∈ Vp q 0 := by
  intro T hT
  have : T = ∅ := by by_contra h; exact hT (by simp [z, Pi.single_apply, h])
  subst this; simp

/-- The even (or odd) supported sets. -/
def Sev (q : Fin m → K) (e : ZMod 2) : Finset (Finset (Fin m)) :=
  (univ : Finset (Finset (Fin m))).filter (fun T => (∀ x ∈ T, q x ≠ 0) ∧ (T.card : ZMod 2) = e)

lemma finrank_Vp_le (q : Fin m → K) (e : ZMod 2) :
    Module.finrank K (Vp q e) ≤ (Sev q e).card := by
  let ρ : Vp q e →ₗ[K] (Sev q e → K) :=
    (LinearMap.funLeft K K (fun T : Sev q e => (T : Finset (Fin m)))).comp (Vp q e).subtype
  have hρ : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    funext T
    by_contra hT
    obtain ⟨h1, h2⟩ := f.2 T hT
    have := congrFun hf ⟨T, by simp only [Sev, mem_filter, mem_univ, true_and]; exact ⟨h1, h2⟩⟩
    exact hT (by simpa [ρ, LinearMap.funLeft] using this)
  have := LinearMap.finrank_le_finrank_of_injective hρ
  simpa using this

lemma card_Sev_le (q : Fin m → K) :
    (Sev q 0).card ≤ 2 ^ ((univ.filter (fun x => q x ≠ 0)).card - 1) := by
  set N := univ.filter (fun x => q x ≠ 0)
  have hsub : ∀ T ∈ Sev q 0, T ⊆ N := by
    intro T hT x hx
    simp only [Sev, mem_filter, mem_univ, true_and] at hT
    simpa [N] using hT.1 x hx
  rcases N.eq_empty_or_nonempty with hN | ⟨k0, hk0⟩
  · rw [hN]
    calc (Sev q 0).card ≤ ({∅} : Finset (Finset (Fin m))).card := by
          apply Finset.card_le_card
          intro T hT
          have := hsub T hT
          rw [hN, Finset.subset_empty] at this
          simp [this]
      _ = 2 ^ ((∅ : Finset (Fin m)).card - 1) := by simp
  · calc (Sev q 0).card ≤ (N.erase k0).powerset.card := by
          apply Finset.card_le_card_of_injOn (fun T => T.erase k0)
          · intro T hT
            simp only [Finset.mem_coe, Finset.mem_powerset]
            exact Finset.erase_subset_erase _ (hsub T hT)
          · intro T hT T' hT' h
            simp only [Finset.mem_coe, Sev, mem_filter, mem_univ, true_and] at hT hT'
            have hc := hT.2; have hc' := hT'.2
            simp only at h
            by_cases a : k0 ∈ T <;> by_cases b : k0 ∈ T'
            · rw [← Finset.insert_erase a, ← Finset.insert_erase b, h]
            · exfalso
              have e1 := Finset.card_erase_add_one a
              rw [h, Finset.erase_eq_of_notMem b] at e1
              rw [← e1, Nat.cast_add, hc'] at hc; exact absurd hc (by decide)
            · exfalso
              have e1 := Finset.card_erase_add_one b
              rw [← h, Finset.erase_eq_of_notMem a] at e1
              rw [← e1, Nat.cast_add, hc] at hc'; exact absurd hc' (by decide)
            · rwa [Finset.erase_eq_of_notMem a, Finset.erase_eq_of_notMem b] at h
      _ = 2 ^ (N.card - 1) := by rw [Finset.card_powerset, Finset.card_erase_of_mem hk0]


section Form

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `P x = x - (Σ x) e_o`. -/
def Pr (o : ι) : (ι → K) →ₗ[K] (ι → K) :=
  LinearMap.id - (∑ i, (LinearMap.proj i : (ι → K) →ₗ[K] K)).smulRight (Pi.single o 1)

lemma Pr_apply (o : ι) (x : ι → K) : Pr o x = x - (∑ i, x i) • Pi.single o 1 := by
  simp [Pr, LinearMap.sum_apply]

/-- The form `B(x, y) = <P x, P y>`. -/
def Bf (o : ι) : LinearMap.BilinForm K (ι → K) :=
  LinearMap.mk₂ K (fun x y => ∑ i, Pr o x i * Pr o y i)
    (fun x x' y => by simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun a x y => by simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun x y y' => by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun a x y => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

lemma Bf_apply (o : ι) (x y : ι → K) : Bf o x y = ∑ i, Pr o x i * Pr o y i := rfl

lemma Bf_isSymm (o : ι) : LinearMap.IsSymm (Bf (K := K) o) :=
  ⟨fun x y => by
    rw [RingHom.id_apply, Bf_apply, Bf_apply]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _⟩

lemma Pr_of_sum_zero (o : ι) {x : ι → K} (hx : ∑ i, x i = 0) : Pr o x = x := by
  simp [Pr_apply, hx]

lemma Bf_U (o : ι) {x y : ι → K} (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    Bf o x y = ∑ i, x i * y i := by
  rw [Bf_apply, Pr_of_sum_zero o hx, Pr_of_sum_zero o hy]

lemma Bf_single (o : ι) (y : ι → K) : Bf o (Pi.single o 1) y = 0 := by
  have : Pr o (Pi.single o (1 : K)) = 0 := by
    rw [Pr_apply]
    have : ∑ i, (Pi.single o (1 : K) : ι → K) i = 1 := by simp
    rw [this, one_smul, sub_self]
  simp [Bf_apply, this]

lemma Bf_one (o : ι) (hn : (Fintype.card ι : K) = 0) (y : ι → K) : Bf o 1 y = 0 := by
  have h1 : Pr o (1 : ι → K) = 1 := by
    rw [Pr_apply]; simp [hn]
  rw [Bf_apply, h1]
  simp only [Pi.one_apply, one_mul, Pr_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

variable {m : ℕ}

lemma basis_form {V : Type*} [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V)
    (v : Module.Basis (Fin m) K V) (hv : B.IsOrthoᵢ v) (x y : V) :
    B x y = ∑ k, v.repr x k * v.repr y k * B (v k) (v k) := by
  have e : B x y = ∑ k, ∑ l, v.repr x k * (v.repr y l * B (v k) (v l)) := by
    have h : B x y = B (∑ k, v.repr x k • v k) (∑ l, v.repr y l • v l) := by
      rw [v.sum_repr, v.sum_repr]
    rw [h]
    simp only [map_sum, LinearMap.map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
  rw [e]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · ring
  · intro l _ hl
    rw [show B (v k) (v l) = 0 from hv (Ne.symm hl)]; ring
  · simp

end Form

lemma Γ_anticomm (q : Fin m → K) (k l : Fin m) :
    Γ q k * Γ q l + Γ q l * Γ q k = if k = l then (2 * q k) • (1 : Module.End K (V2 K m)) else 0 := by
  split_ifs with h
  · subst h; rw [Γ_sq, ← add_smul, two_mul]
  · rw [Γ_anti q h]; abel

section Cliff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (o : ι) (v : Module.Basis (Fin m) K (ι → K))

/-- `q_k = B(v_k, v_k)`. -/
def qf (k : Fin m) : K := Bf o (v k) (v k)

/-- The Clifford map. -/
def C : (ι → K) →ₗ[K] Module.End K (V2 K m) :=
  ∑ k, (v.coord k).smulRight (Γ (qf o v) k)

lemma C_apply (x : ι → K) : C o v x = ∑ k, v.repr x k • Γ (qf o v) k := by
  simp [C, LinearMap.sum_apply]

variable {o v}

lemma C_cliff (hv : (Bf o).IsOrthoᵢ v) (x y : ι → K) :
    C o v x * C o v y + C o v y * C o v x = (2 * Bf o x y) • (1 : Module.End K (V2 K m)) := by
  rw [C_apply, C_apply, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := univ) (t := univ)
    (f := fun i j => (v.repr y) i • Γ (qf o v) i * (v.repr x) j • Γ (qf o v) j),
    ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, smul_mul_smul_comm, mul_comm ((v.repr y) _) ((v.repr x) _),
    ← smul_add, Γ_anticomm, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    basis_form (Bf o) v hv x y, Finset.mul_sum, Finset.sum_smul, smul_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [qf]; congr 1; ring

lemma C_cliff_U (hv : (Bf o).IsOrthoᵢ v) {x y : ι → K} (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    C o v x * C o v y + C o v y * C o v x = (2 * ∑ i, x i * y i) • (1 : Module.End K (V2 K m)) := by
  rw [C_cliff hv, Bf_U o hx hy]

lemma C_comm_D (x : ι → K) (j : Fin m) : Commute (C o v x) (D (qf o v) j) := by
  rw [C_apply]
  exact Commute.sum_left _ _ _ fun k _ => (show Commute _ _ from Γ_D_comm _ k j).smul_left _

lemma C_mem (x : ι → K) {e : ZMod 2} {f : V2 K m} (hf : f ∈ Vp (qf o v) e) :
    C o v x f ∈ Vp (qf o v) (e + 1) := by
  rw [C_apply, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Γ_mem _ k hf)

/-- At least two of the `q_k` vanish. -/
lemma card_N_add_two (hv : (Bf o).IsOrthoᵢ v) (hn : (Fintype.card ι : K) = 0) {o' : ι} (ho : o' ≠ o) :
    (univ.filter (fun k => qf o v k ≠ 0)).card + 2 ≤ m := by
  -- radical vectors have vanishing coordinates at `q ≠ 0`
  have hrad : ∀ w : ι → K, (∀ y, Bf o w y = 0) → ∀ k, qf o v k ≠ 0 → v.repr w k = 0 := by
    intro w hw k hk
    have := hw (v k)
    rw [basis_form (Bf o) v hv, Finset.sum_eq_single k] at this
    · simp only [Module.Basis.repr_self, Finsupp.single_eq_same, mul_one] at this
      exact (mul_eq_zero.1 this).resolve_right hk
    · intro l _ hl; simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne hl]
    · simp
  let Z := {k : Fin m // qf o v k = 0}
  let φ : (ι → K) → (Z → K) := fun w k => v.repr w k
  have hli : LinearIndependent K ![φ (Pi.single o 1), φ 1] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    set w : ι → K := s • Pi.single o 1 + t • 1
    have hw : ∀ y, Bf o w y = 0 := by
      intro y; simp [w, Bf_single, Bf_one o hn]
    have hrep : v.repr w = 0 := by
      ext k
      by_cases hk : qf o v k = 0
      · have := congrFun hst ⟨k, hk⟩
        simpa [φ, w] using this
      · exact hrad w hw k hk
    have hw0 : w = 0 := by simpa using hrep
    have h1 := congrFun hw0 o'
    have h2 := congrFun hw0 o
    simp [w, Pi.single_apply, ho] at h1 h2
    exact ⟨by simpa [h1] using h2, h1⟩
  have h2 := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at h2
  have h3 : Fintype.card Z = (univ.filter (fun k => qf o v k = 0)).card := Fintype.card_subtype _
  have h4 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (fun k => qf o v k ≠ 0)
  simp only [not_not, Finset.card_univ, Fintype.card_fin] at h4
  omega

section Act

/-- Permutation action `(σ x)_i = x_{σ⁻¹ i}`, so `σ e_i = e_{σ i}`. -/
def act (σ : Perm ι) : (ι → K) →ₗ[K] (ι → K) := LinearMap.funLeft K K ⇑σ⁻¹

omit [Fintype ι] in
@[simp] lemma act_apply (σ : Perm ι) (x : ι → K) (i : ι) : act σ x i = x (σ⁻¹ i) := rfl

omit [Fintype ι] in
lemma act_mul (a b : Perm ι) (x : ι → K) : act (a * b) x = act a (act b x) := by
  funext i; simp [mul_inv_rev, Perm.mul_apply]

omit [Fintype ι] in
@[simp] lemma act_one (x : ι → K) : act 1 x = x := by funext i; simp

lemma sum_act (σ : Perm ι) (x : ι → K) : ∑ i, act σ x i = ∑ i, x i := by
  simp only [act_apply]; exact Equiv.sum_comp σ⁻¹ x

/-- `r = e_i - e_j`. -/
def rv (i j : ι) : ι → K := Pi.single i 1 - Pi.single j 1

lemma sum_rv (i j : ι) : ∑ k, (rv i j : ι → K) k = 0 := by simp [rv, Finset.sum_sub_distrib]

lemma dot_rv (i j : ι) (u : ι → K) : ∑ k, rv i j k * u k = u i - u j := by
  simp [rv, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

lemma dot_rv_self {i j : ι} (h : i ≠ j) : ∑ k, rv i j k * (rv i j k : K) = 2 := by
  rw [dot_rv]; simp [rv, Pi.single_apply, h, Ne.symm h]; norm_num

omit [Fintype ι] in
lemma act_swap (i j : ι) (u : ι → K) : act (swap i j) u = u - (u i - u j) • rv i j := by
  funext k
  simp only [act_apply, swap_inv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rv, Pi.single_apply]
  by_cases hi : k = i
  · subst hi; by_cases hj : k = j
    · subst hj; simp
    · simp [swap_apply_left, hj]
  · by_cases hj : k = j
    · subst hj; simp [swap_apply_right, hi]
    · simp [swap_apply_of_ne_of_ne hi hj, hi, hj]

end Act

lemma C_sq (hv : (Bf o).IsOrthoᵢ v) (h2 : (2 : K) ≠ 0) (x : ι → K) :
    C o v x * C o v x = Bf o x x • (1 : Module.End K (V2 K m)) := by
  have h := C_cliff hv x x
  rw [← two_smul K (C o v x * C o v x), mul_smul] at h
  exact smul_right_injective _ h2 h

lemma refl_C (hv : (Bf o).IsOrthoᵢ v) (h2 : (2 : K) ≠ 0) {i j : ι} (hij : i ≠ j) {u : ι → K}
    (hu : ∑ k, u k = 0) :
    C o v (rv i j) * C o v u = - (C o v (act (swap i j) u) * C o v (rv i j)) := by
  have h1 := C_cliff_U hv (sum_rv i j) hu
  have hrr := C_sq hv h2 (rv i j)
  rw [Bf_U o (sum_rv i j) (sum_rv i j), dot_rv_self hij] at hrr
  rw [dot_rv] at h1
  rw [act_swap, map_sub, map_smul, sub_mul, smul_mul_assoc, hrr, neg_sub, eq_sub_iff_add_eq,
    h1, smul_smul, mul_comm]


section EndLemmas
variable {M : Type*} [AddCommGroup M] [Module K M]
lemma eneg_mul (A B : Module.End K M) : -A * B = -(A * B) := neg_mul A B
lemma emul_neg (A B : Module.End K M) : A * -B = -(A * B) := mul_neg A B
lemma eneg_smul (A : Module.End K M) (c : K) : (-c) • A = -(c • A) := neg_smul c A
end EndLemmas

/-- Lifts of permutations. -/
def Lift (σ : Perm ι) : Prop :=
  ∃ (X Xt : Module.End K (V2 K m)) (k : ℕ), Perm.sign σ = (-1) ^ k ∧
    (∀ u : ι → K, ∑ i, u i = 0 → X * C o v u = ((-1 : K) ^ k) • (C o v (act σ u) * X)) ∧
    (∀ u : ι → K, ∑ i, u i = 0 → Xt * C o v u = ((-1 : K) ^ k) • (C o v (act σ⁻¹ u) * Xt)) ∧
    Xt * X = ((2 : K) ^ k) • (1 : Module.End K (V2 K m)) ∧
    (∀ j, Commute X (D (qf o v) j)) ∧
    (∀ (e : ZMod 2) (f : V2 K m), f ∈ Vp (qf o v) e → X f ∈ Vp (qf o v) (e + k))

lemma lift_exists (hv : (Bf o).IsOrthoᵢ v) (h2 : (2 : K) ≠ 0) (σ : Perm ι) : Lift (o := o) (v := v) σ := by
  induction σ using Perm.swap_induction_on with
  | one =>
    refine ⟨1, 1, 0, by simp, fun u _ => by simp, fun u _ => by simp, by simp,
      fun j => Commute.one_left _, fun e f hf => by simpa using hf⟩
  | swap_mul σ x y hxy ih =>
    obtain ⟨X, Xt, k, hs, h1, h2', h3, h4, h5⟩ := ih
    set R := C o v (rv x y)
    refine ⟨R * X, Xt * R, k + 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Perm.sign_mul, Perm.sign_swap hxy, hs, pow_succ, mul_comm]
    · intro u hu
      rw [mul_assoc, h1 u hu, mul_smul_comm, ← mul_assoc, refl_C hv h2 hxy (by rwa [sum_act]),
        act_mul, pow_succ, mul_neg_one, eneg_mul, eneg_smul, smul_neg, mul_assoc]
    · intro u hu
      have e1 : Xt * R * C o v u = - ((Xt * C o v (act (swap x y) u)) * R) := by
        rw [mul_assoc, refl_C hv h2 hxy hu, emul_neg, mul_assoc]
      rw [e1, h2' _ (by rwa [sum_act]), mul_inv_rev, swap_inv, act_mul, pow_succ, mul_neg_one,
        eneg_smul, smul_mul_assoc, mul_assoc]
    · rw [mul_assoc, ← mul_assoc R, C_sq hv h2, Bf_U o (sum_rv x y) (sum_rv x y), dot_rv_self hxy,
        smul_mul_assoc, one_mul, mul_smul_comm, h3, smul_smul, pow_succ, mul_comm]
    · intro j; exact (C_comm_D _ j).mul_left (h4 j)
    · intro e f hf
      have := C_mem (o := o) (v := v) (rv x y) (h5 e f hf)
      rw [mul_apply_eq_comp]
      convert this using 2; push_cast; ring

end Cliff


section Cycle

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma act_single (g : Perm ι) (y : ι) : act g (Pi.single y (1 : K)) = Pi.single (g y) 1 := by
  funext i; simp only [act_apply, Pi.single_apply]
  congr 1; apply propext; constructor
  · rintro rfl; simp
  · rintro rfl; simp

lemma sum_neg_one_pow_even (j : ℕ) : ∑ k ∈ range (j + j), (-1 : K) ^ k = 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j + 1 + (j + 1) = j + j + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, pow_succ]
    ring

/-- An even cycle gives `a, b ∈ U` with `g a = -a` and `<a, b> = 2`. -/
lemma cycle_vec (g : Perm ι) (x : ι) (hL : Even (minimalPeriod g x)) :
    ∃ a b : ι → K, ∑ i, a i = 0 ∧ ∑ i, b i = 0 ∧ act g a = -a ∧ ∑ i, a i * b i = 2 := by
  set L := minimalPeriod g x with hLdef
  have hpos : 0 < L := by
    refine IsPeriodicPt.minimalPeriod_pos (orderOf_pos g) ?_
    show (⇑g)^[orderOf g] x = x
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
  obtain ⟨j, hj⟩ := hL
  have hL2 : 2 ≤ L := by omega
  have hper : (g ^ L) x = x := by
    have := Function.iterate_minimalPeriod (f := ⇑g) (x := x)
    rwa [Equiv.Perm.iterate_eq_pow] at this
  have hinj : ∀ k l, k < L → l < L → (g ^ k) x = (g ^ l) x → k = l := by
    intro k l hk hl h
    rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow] at h
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hk hl).1 h
  let f : ℕ → ι → K := fun k => (-1 : K) ^ k • Pi.single ((g ^ k) x) 1
  set a : ι → K := ∑ k ∈ range L, f k with ha
  refine ⟨a, Pi.single x 1 - Pi.single (g x) 1, ?_, ?_, ?_, ?_⟩
  · rw [ha]; simp only [Finset.sum_apply, f, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, ite_true, mul_one]
    rw [hj]; exact sum_neg_one_pow_even j
  · simp [Finset.sum_sub_distrib]
  · have h1 : act g a = - ∑ k ∈ range L, f (k + 1) := by
      rw [ha, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f, map_smul, act_single, pow_succ', Perm.mul_apply]
      rw [neg_one_mul, neg_smul, neg_neg]
    have h2 : ∑ k ∈ range L, f (k + 1) = a := by
      have e := Finset.sum_range_succ' f L
      rw [Finset.sum_range_succ] at e
      have hfL : f L = f 0 := by
        simp only [f, hper, pow_zero, Perm.one_apply, one_smul]
        rw [hj, ← two_mul, pow_mul]; simp
      rw [hfL, add_left_inj] at e
      rw [ha, e]
    rw [h1, h2]
  · have hax : a x = 1 := by
      rw [ha, Finset.sum_apply, Finset.sum_eq_single 0]
      · simp [f, Pi.single_apply]
      · intro k hk hk0
        have : (g ^ k) x ≠ x := fun h =>
          hk0 (hinj k 0 (Finset.mem_range.1 hk) hpos (by simpa using h))
        simp [f, Pi.single_apply, Ne.symm this]
      · intro h; exact absurd (Finset.mem_range.2 hpos) h
    have hagx : a (g x) = -1 := by
      rw [ha, Finset.sum_apply, Finset.sum_eq_single 1]
      · simp [f, Pi.single_apply]
      · intro k hk hk1
        have : (g ^ k) x ≠ g x := fun h =>
          hk1 (hinj k 1 (Finset.mem_range.1 hk) (by omega) (by simpa using h))
        simp [f, Pi.single_apply, Ne.symm this]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    simp only [mul_comm (a _), Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hax, hagx]
    ring

end Cycle


section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {o : ι} {v : Module.Basis (Fin m) K (ι → K)}

lemma trace_eq_zero_of_anti (hv : (Bf o).IsOrthoᵢ v) (h2 : (2 : K) ≠ 0)
    (Y : Module.End K (V2 K m)) {a b : ι → K} (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (hab : ∑ i, a i * b i = 2) (hY : Y * C o v a = -(C o v a * Y)) :
    LinearMap.trace K (V2 K m) Y = 0 := by
  have hc := C_cliff_U hv ha hb
  rw [hab] at hc
  have e1 : LinearMap.trace K (V2 K m) (Y * (C o v a * C o v b)) =
      - LinearMap.trace K (V2 K m) (Y * (C o v b * C o v a)) := by
    rw [← mul_assoc, hY, eneg_mul, map_neg, mul_assoc, LinearMap.trace_mul_comm, mul_assoc]
  have e2 : LinearMap.trace K (V2 K m) (Y * (C o v a * C o v b + C o v b * C o v a)) =
      (2 * 2) * LinearMap.trace K (V2 K m) Y := by
    rw [hc, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
  rw [mul_add, map_add, e1, neg_add_cancel] at e2
  have h4 : (2 * 2 : K) ≠ 0 := mul_ne_zero h2 h2
  exact (mul_eq_zero.1 e2.symm).resolve_left h4

lemma neg_one_pow_K_of_sign {k : ℕ} (h : ((-1 : ℤˣ) ^ k) = 1) : Even k := by
  rwa [neg_one_pow_eq_one_iff_even (by decide)] at h

theorem card_le_Sev (hv : (Bf o).IsOrthoᵢ v) (h2 : (2 : K) ≠ 0) (E : Finset (Perm ι))
    (hE : IsECI E) (hA : ∀ a ∈ E, Perm.sign a = 1) :
    E.card ≤ (Sev (qf o v) 0).card := by
  choose X Xt k hs h1 h1' h3 h4 h5 using fun σ => lift_exists (o := o) (v := v) hv h2 σ
  have hev : ∀ σ ∈ E, Even (k σ) := fun σ hσ =>
    neg_one_pow_K_of_sign (by rw [← hs σ, hA σ hσ])
  have hone : ∀ σ ∈ E, ((-1 : K) ^ k σ) = 1 := fun σ hσ => (hev σ hσ).neg_one_pow
  -- off-diagonal traces vanish
  have hoff : ∀ σ ∈ E, ∀ π ∈ E, σ ≠ π → LinearMap.trace K (V2 K m) (Xt σ * X π) = 0 := by
    intro σ hσ π hπ hne
    obtain ⟨x, hx⟩ := hE σ hσ π hπ hne
    obtain ⟨a, b, ha, hb, hga, hab⟩ := cycle_vec (K := K) (σ⁻¹ * π) x hx
    refine trace_eq_zero_of_anti hv h2 _ ha hb hab ?_
    rw [mul_assoc, h1 π a ha, hone π hπ, one_smul, ← mul_assoc,
      h1' σ _ (by rwa [sum_act]), hone σ hσ, one_smul, ← act_mul, hga, map_neg, eneg_mul,
      eneg_mul, mul_assoc]
  have hfin : Module.finrank K (V2 K m) = 2 ^ m := by
    simp [Module.finrank_fintype_fun_eq_card, Fintype.card_finset]
  have hdiag : ∀ σ, LinearMap.trace K (V2 K m) (Xt σ * X σ) ≠ 0 := by
    intro σ
    rw [h3, map_smul, LinearMap.trace_one, hfin, smul_eq_mul]
    push_cast
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h2)
  -- linear independence
  let w : E → V2 K m := fun π => X π (z ∅)
  have hw : LinearIndependent K w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc σ
    set A : Module.End K (V2 K m) := ∑ i, c i • X i
    have hA0 : A (z ∅) = 0 := by
      simpa [A, LinearMap.sum_apply] using hc
    have hAc : ∀ j, Commute A (D (qf o v) j) := fun j =>
      Commute.sum_left _ _ _ fun i _ => (h4 i j).smul_left _
    have hA : A = 0 := eq_zero_of_comm _ A hAc hA0
    have := congrArg (fun B => LinearMap.trace K (V2 K m) (Xt σ * B)) hA
    simp only [A, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, mul_zero,
      map_zero] at this
    rw [Finset.sum_eq_single σ] at this
    · exact (mul_eq_zero.1 this).resolve_right (hdiag σ)
    · intro π _ hπ
      rw [hoff σ σ.2 π π.2 (fun h => hπ (Subtype.ext h.symm)), mul_zero]
    · simp
  have hmem : ∀ π : E, w π ∈ Vp (qf o v) 0 := by
    intro π
    have := h5 π 0 (z ∅) (z_empty_mem _)
    have hk : ((k π : ℕ) : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.2 (hev π π.2)
    rwa [hk, add_zero] at this
  let w' : E → Vp (qf o v) 0 := fun π => ⟨w π, hmem π⟩
  have hw' : LinearIndependent K w' :=
    LinearIndependent.of_comp (Vp (qf o v) 0).subtype hw
  have := hw'.fintype_card_le_finrank
  rw [Fintype.card_coe] at this
  exact this.trans (finrank_Vp_le _ _)

end Main

/-- Core bound: `p` an odd prime dividing `|ι|`, `E` an ECI family of even permutations. -/
theorem card_le_of_even {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hpn : p ∣ Fintype.card ι) (h2ι : 2 ≤ Fintype.card ι) (E : Finset (Perm ι))
    (hE : IsECI E) (hA : ∀ a ∈ E, Perm.sign a = 1) :
    E.card ≤ 2 ^ (Fintype.card ι - 3) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this
    exact hp2 this
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero h2
  have hn : (Fintype.card ι : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpn
  obtain ⟨o, o', hoo⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (Bf_isSymm (K := ZMod p) o)
  have hm : Module.finrank (ZMod p) (ι → ZMod p) = Fintype.card ι :=
    Module.finrank_fintype_fun_eq_card _
  have h1 := card_le_Sev hv h2 E hE hA
  have hS := card_Sev_le (qf o v)
  have hN := card_N_add_two hv hn (Ne.symm hoo)
  refine h1.trans (hS.trans (Nat.pow_le_pow_right (by norm_num) ?_))
  omega

end ECI.ThmA


namespace ECI

/-- Membership in `Aₙ` is decided by the sign. (Mathlib's instance search for this predicate
does not terminate within the memory cap here, so we give the instance directly.) -/
instance decMemAlternating {α : Type*} [Fintype α] [DecidableEq α] :
    DecidablePred (· ∈ alternatingGroup α) :=
  fun _ => decidable_of_iff _ Equiv.Perm.mem_alternatingGroup.symm

/-- An integer `n ≥ 1` that is not a power of `2` has an odd prime factor. -/
lemma exists_odd_prime_dvd {n : ℕ} (h0 : n ≠ 0) (hn : ∀ k, n ≠ 2 ^ k) :
    ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ n := by
  obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd h0
  have hm1 : m ≠ 1 := by rintro rfl; exact hn k (by simpa using hnm)
  refine ⟨m.minFac, Nat.minFac_prime hm1, ?_, ?_⟩
  · intro h2
    have : 2 ∣ m := h2 ▸ Nat.minFac_dvd m
    exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 this)
  · rw [hnm]; exact Dvd.dvd.mul_left (Nat.minFac_dvd m) _

/-- **Theorem 1, even part.** For `n ≥ 3` not a power of `2`, an ECI family has at most
`2^(n-3)` even members. -/
theorem thmA_even (n : ℕ) (h3 : 3 ≤ n) (hn : ∀ k, n ≠ 2 ^ k) (F : Finset (Perm (Fin n)))
    (hF : IsECI F) : (F.filter (· ∈ alternatingGroup (Fin n))).card ≤ 2 ^ (n - 3) := by
  obtain ⟨p, hp, hp2, hpn⟩ := exists_odd_prime_dvd (by omega) hn
  have := Fact.mk hp
  have := ThmA.card_le_of_even (ι := Fin n) p hp2 (by simpa using hpn) (by simp; omega)
    (F.filter (· ∈ alternatingGroup (Fin n)))
    (fun a ha b hb hab => hF a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab)
    (fun a ha => Equiv.Perm.mem_alternatingGroup.1 (Finset.mem_filter.1 ha).2)
  simpa using this

/-- **Theorem 1, odd part.** For `n ≥ 3` not a power of `2`, an ECI family has at most
`2^(n-3)` odd members. -/
theorem thmA_odd (n : ℕ) (h3 : 3 ≤ n) (hn : ∀ k, n ≠ 2 ^ k) (F : Finset (Perm (Fin n)))
    (hF : IsECI F) : (F.filter (· ∉ alternatingGroup (Fin n))).card ≤ 2 ^ (n - 3) := by
  set t : Perm (Fin n) := swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have ht : Perm.sign t = -1 := Perm.sign_swap (by simp [Fin.ext_iff])
  set F2 := F.filter (· ∉ alternatingGroup (Fin n))
  set G := F2.map (mulRightEmbedding t)
  have hG : IsECI G := by
    intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
    have hne : a' ≠ b' := fun h => hab (by rw [h])
    have := exists_even_conj t⁻¹ _
      (hF a' (Finset.mem_filter.1 ha').1 b' (Finset.mem_filter.1 hb').1 hne)
    simpa [mul_inv_rev, mul_assoc] using this
  have hGsub : G.filter (· ∈ alternatingGroup (Fin n)) = G := by
    refine Finset.filter_true_of_mem fun a ha => ?_
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
    have h2 := (Finset.mem_filter.1 ha').2
    rw [Equiv.Perm.mem_alternatingGroup] at h2 ⊢
    rw [mulRightEmbedding_apply, map_mul, ht]
    rcases Int.units_eq_one_or (Perm.sign a') with h | h
    · exact absurd h h2
    · rw [h]; decide
  have := thmA_even n h3 hn G hG
  rwa [hGsub, Finset.card_map] at this

/-- **Theorem 1, total.** For `n ≥ 3` not a power of `2`, an ECI family in `Sₙ` has at most
`2^(n-2)` members. -/
theorem thmA_card (n : ℕ) (h3 : 3 ≤ n) (hn : ∀ k, n ≠ 2 ^ k) (F : Finset (Perm (Fin n)))
    (hF : IsECI F) : F.card ≤ 2 ^ (n - 2) := by
  rw [← Finset.card_filter_add_card_filter_not (s := F) (· ∈ alternatingGroup (Fin n))]
  have h1 := thmA_even n h3 hn F hF
  have h2 := thmA_odd n h3 hn F hF
  have : 2 ^ (n - 2) = 2 ^ (n - 3) + 2 ^ (n - 3) := by
    rw [show n - 2 = n - 3 + 1 by omega, pow_succ]; ring
  omega

/-- **Theorem 1 (thm:A).** Let `n ≥ 3` be not a power of `2`. Every ECI family `F ⊆ Sₙ` has
`|F| ≤ 2^(n-2)`, `|F ∩ Aₙ| ≤ 2^(n-3)` and `|F \ Aₙ| ≤ 2^(n-3)`. -/
theorem thmA (n : ℕ) (h3 : 3 ≤ n) (hn : ∀ k, n ≠ 2 ^ k) (F : Finset (Perm (Fin n)))
    (hF : IsECI F) :
    F.card ≤ 2 ^ (n - 2) ∧
      (F.filter (· ∈ alternatingGroup (Fin n))).card ≤ 2 ^ (n - 3) ∧
      (F.filter (· ∉ alternatingGroup (Fin n))).card ≤ 2 ^ (n - 3) :=
  ⟨thmA_card n h3 hn F hF, thmA_even n h3 hn F hF, thmA_odd n h3 hn F hF⟩

end ECI

end
