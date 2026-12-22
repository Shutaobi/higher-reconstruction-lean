import HigherReconstruction.PeifferWords
import HigherReconstruction.PeifferTruncation
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Single and double words for an idempotent

All tensor products in the construction use the given field. Balancing
over the corner is a *conclusion* after taking the degree −2 boundary
quotient. No completeness, topology, finite-dimensionality or NCCR inputs.
-/

noncomputable section
namespace HigherReconstruction

open scoped TensorProduct
open TwoTerm

/-- The only datum beyond a unital k-algebra is an idempotent. -/
structure IdempotentWords (k Λ : Type*) [Field k] [Ring Λ] [Algebra k Λ] where
  e : Λ
  he : e * e = e

namespace IdempotentWords

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : IdempotentWords k Λ)

/-- Λe, eΛ, eΛe as actual subspaces of Λ. -/
def L : Submodule k Λ where
  carrier := {x | x * X.e = x}
  zero_mem' := zero_mul _
  add_mem' := by
    intro x y hx hy
    exact (add_mul x y X.e).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by
    intro r x hx
    exact (smul_mul_assoc r x X.e).trans (congrArg (r • ·) hx)

def R : Submodule k Λ where
  carrier := {x | X.e * x = x}
  zero_mem' := mul_zero _
  add_mem' := by
    intro x y hx hy
    exact (mul_add X.e x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by
    intro r x hx
    change X.e * (r • x) = r • x
    rw [mul_smul_comm]
    exact congrArg (r • ·) hx

def C : Submodule k Λ := X.L ⊓ X.R

def cutL (x : Λ) : X.L := ⟨x * X.e, by
  change x * X.e * X.e = x * X.e
  rw [mul_assoc, X.he]⟩

def cutR (x : Λ) : X.R := ⟨X.e * x, by
  change X.e * (X.e * x) = X.e * x
  rw [← mul_assoc, X.he]⟩

def cutC (x : Λ) : X.C := ⟨X.e * x * X.e, by
  constructor
  · change X.e * x * X.e * X.e = X.e * x * X.e
    rw [mul_assoc, X.he]
  · change X.e * (X.e * x * X.e) = X.e * x * X.e
    rw [← mul_assoc, ← mul_assoc, X.he]⟩

theorem cutL_fixed (x : X.L) : X.cutL x.val = x := Subtype.ext x.property
theorem cutR_fixed (x : X.R) : X.cutR x.val = x := Subtype.ext x.property

theorem cutC_fixed (a : X.C) : X.cutC a.val = a := by
  apply Subtype.ext
  change X.e * a.val * X.e = a.val
  exact (congrArg (· * X.e) (show X.e * a.val = a.val from a.property.2)).trans a.property.1

/-- Degree −1, and degree −2 with the order x ⊗ (a ⊗ y). -/
abbrev U := X.L ⊗[k] X.R
abbrev V := X.L ⊗[k] (X.C ⊗[k] X.R)

def word (x y : Λ) : X.U := X.cutL x ⊗ₜ[k] X.cutR y

def double (x a y : Λ) : X.V := X.cutL x ⊗ₜ[k] (X.cutC a ⊗ₜ[k] X.cutR y)

theorem word_pure (x : X.L) (y : X.R) :
    X.word x.val y.val = x ⊗ₜ[k] y := by
  rw [word, cutL_fixed, cutR_fixed]

theorem double_pure (x : X.L) (a : X.C) (y : X.R) :
    X.double x.val a.val y.val = x ⊗ₜ[k] (a ⊗ₜ[k] y) := by
  rw [double, cutL_fixed, cutC_fixed, cutR_fixed]

theorem span1 (P : X.U → Prop) (h₀ : P 0)
    (hp : ∀ x y, x * X.e = x → X.e * y = y → P (X.word x y))
    (ha : ∀ u v, P u → P v → P (u + v)) (w : X.U) : P w := by
  refine TensorProduct.induction_on w h₀ ?_ ha
  intro x y
  rw [← X.word_pure x y]
  exact hp _ _ x.property y.property

theorem span2 (P : X.V → Prop) (h₀ : P 0)
    (hp : ∀ x a y, x * X.e = x → X.e * a = a → a * X.e = a → X.e * y = y →
      P (X.double x a y))
    (ha : ∀ u v, P u → P v → P (u + v)) (w : X.V) : P w := by
  refine TensorProduct.induction_on w h₀ ?_ ha
  intro x s
  refine TensorProduct.induction_on s ?_ ?_ ?_
  · rw [TensorProduct.tmul_zero]
    exact h₀
  · intro a y
    rw [← X.double_pure x a y]
    exact hp _ _ _ x.property a.property.2 a.property.1 y.property
  · intro u v hu hv
    rw [TensorProduct.tmul_add]
    exact ha _ _ hu hv

/-- Restrict multiplication to the specified corners. -/
def cornerMul (A B C : Submodule k Λ)
    (h : ∀ (a : A) (b : B), a.val * b.val ∈ C) : A →ₗ[k] B →ₗ[k] C :=
  LinearMap.mk₂ k (fun a b => (⟨a.val * b.val, h a b⟩ : C))
    (by intro x y z; exact Subtype.ext (add_mul x.val y.val z.val))
    (by intro r x y; exact Subtype.ext (smul_mul_assoc r x.val y.val))
    (by intro x y z; exact Subtype.ext (mul_add x.val y.val z.val))
    (by
      intro r x y
      apply Subtype.ext
      change x.val * (r • y.val) = r • (x.val * y.val)
      rw [mul_smul_comm])

def LC : X.L →ₗ[k] X.C →ₗ[k] X.L :=
  cornerMul X.L X.C X.L (by
    intro x a
    change x.val * a.val * X.e = x.val * a.val
    rw [mul_assoc, show a.val * X.e = a.val from a.property.1])

def CR : X.C →ₗ[k] X.R →ₗ[k] X.R :=
  cornerMul X.C X.R X.R (by
    intro a y
    change X.e * (a.val * y.val) = a.val * y.val
    rw [← mul_assoc, show X.e * a.val = a.val from a.property.2])

def RL : X.R →ₗ[k] X.L →ₗ[k] X.C :=
  cornerMul X.R X.L X.C (by
    intro y x
    constructor
    · change y.val * x.val * X.e = y.val * x.val
      rw [mul_assoc, show x.val * X.e = x.val from x.property]
    · change X.e * (y.val * x.val) = y.val * x.val
      rw [← mul_assoc, show X.e * y.val = y.val from y.property])

def d₁ : X.U →ₗ[k] Λ :=
  TensorProduct.lift ((LinearMap.mul k Λ).compl₁₂ X.L.subtype X.R.subtype)

def d₂ : X.V →ₗ[k] X.U :=
  let pos : X.V →ₗ[k] X.U := (TensorProduct.map (TensorProduct.lift X.LC) (LinearMap.id : X.R →ₗ[k] X.R)).comp
    (TensorProduct.assoc k X.L X.C X.R).symm.toLinearMap
  let neg : X.V →ₗ[k] X.U :=
    TensorProduct.map (LinearMap.id : X.L →ₗ[k] X.L) (TensorProduct.lift X.CR)
  { toFun := fun v => pos v - neg v
    map_add' := by
      intro v w
      rw [map_add, map_add]
      abel
    map_smul' := by
      intro r v
      rw [map_smul, map_smul, RingHom.id_apply, smul_sub] }

theorem d₁_pure (x : X.L) (y : X.R) :
    X.d₁ (x ⊗ₜ[k] y) = x.val * y.val := by
  simp only [d₁, TensorProduct.lift.tmul]
  rfl

theorem d₂_pure (x : X.L) (a : X.C) (y : X.R) :
    X.d₂ (x ⊗ₜ[k] (a ⊗ₜ[k] y)) =
      (X.LC x a ⊗ₜ[k] y) - (x ⊗ₜ[k] X.CR a y) := by
  simp only [d₂, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, TensorProduct.lift.tmul,
    LinearMap.id_apply]

theorem d₁_word (x y : Λ) (hx : x * X.e = x) (hy : X.e * y = y) :
    X.d₁ (X.word x y) = x * y := by
  rw [word, d₁_pure]
  exact congrArg₂ (· * ·) hx hy

theorem d₂_word (x a y : Λ) (hx : x * X.e = x) (ha : X.e * a = a)
    (ha' : a * X.e = a) (hy : X.e * y = y) :
    X.d₂ (X.double x a y) = X.word (x*a) y - X.word x (a*y) := by
  let l : X.L := ⟨x, hx⟩
  let c : X.C := ⟨a, ha', ha⟩
  let r : X.R := ⟨y, hy⟩
  change X.d₂ (X.double l.val c.val r.val) =
    X.word (X.LC l c).val r.val - X.word l.val (X.CR c r).val
  rw [X.double_pure, X.d₂_pure, X.word_pure, X.word_pure]

theorem dd (v : X.V) : X.d₁ (X.d₂ v) = 0 := by
  refine X.span2 (fun v => X.d₁ (X.d₂ v) = 0) (by simp) ?_ ?_ v
  · intro x a y hx ha ha' hy
    rw [X.d₂_word x a y hx ha ha' hy, map_sub, X.d₁_word _ _ (by rw [mul_assoc, ha']) hy,
      X.d₁_word _ _ hx (by rw [← mul_assoc, ha]), mul_assoc, sub_self]
  · intro u w hu hw
    rw [map_add, map_add, hu, hw, zero_add]

/-- Outer multiplication acts on the leftmost or rightmost factor. -/
def shiftL : Λ →ₗ[k] X.L →ₗ[k] X.L :=
  LinearMap.mk₂ k (fun z u => (⟨z * u.val, by
    change z * u.val * X.e = z * u.val
    rw [mul_assoc, show u.val * X.e = u.val from u.property]⟩ : X.L))
    (by intro x y u; exact Subtype.ext (add_mul x y u.val))
    (by intro r z u; exact Subtype.ext (smul_mul_assoc r z u.val))
    (by intro z u v; exact Subtype.ext (mul_add z u.val v.val))
    (by
      intro r z u
      apply Subtype.ext
      change z * (r • u.val) = r • (z * u.val)
      rw [mul_smul_comm])

def shiftR : Λ →ₗ[k] X.R →ₗ[k] X.R :=
  LinearMap.mk₂ k (fun z u => (⟨u.val * z, by
    change X.e * (u.val * z) = u.val * z
    rw [← mul_assoc, show X.e * u.val = u.val from u.property]⟩ : X.R))
    (by intro x y u; exact Subtype.ext (mul_add u.val x y))
    (by
      intro r z u
      apply Subtype.ext
      change u.val * (r • z) = r • (u.val * z)
      rw [mul_smul_comm])
    (by intro z u v; exact Subtype.ext (add_mul u.val v.val z))
    (by intro r z u; exact Subtype.ext (smul_mul_assoc r u.val z))

def first {A B : Type*} [AddCommMonoid A] [Module k A] [AddCommMonoid B]
    [Module k B] (f : Λ →ₗ[k] A →ₗ[k] A) :
    Λ →ₗ[k] (A ⊗[k] B) →ₗ[k] (A ⊗[k] B) where
  toFun z := TensorProduct.map (f z) (LinearMap.id : B →ₗ[k] B)
  map_add' z t := by rw [map_add, TensorProduct.map_add_left]
  map_smul' r z := by rw [map_smul, TensorProduct.map_smul_left, RingHom.id_apply]

def last {A B : Type*} [AddCommMonoid A] [Module k A] [AddCommMonoid B]
    [Module k B] (f : Λ →ₗ[k] B →ₗ[k] B) :
    Λ →ₗ[k] (A ⊗[k] B) →ₗ[k] (A ⊗[k] B) where
  toFun z := TensorProduct.map (LinearMap.id : A →ₗ[k] A) (f z)
  map_add' z t := by rw [map_add, TensorProduct.map_add_right]
  map_smul' r z := by rw [map_smul, TensorProduct.map_smul_right, RingHom.id_apply]

theorem first_pure {A B : Type*} [AddCommMonoid A] [Module k A] [AddCommMonoid B]
    [Module k B] (f : Λ →ₗ[k] A →ₗ[k] A) (z : Λ) (x : A) (y : B) :
    first (B := B) f z (x ⊗ₜ[k] y) = f z x ⊗ₜ[k] y :=
  TensorProduct.map_tmul (f z) (LinearMap.id : B →ₗ[k] B) _ _

theorem last_pure {A B : Type*} [AddCommMonoid A] [Module k A] [AddCommMonoid B]
    [Module k B] (f : Λ →ₗ[k] B →ₗ[k] B) (z : Λ) (x : A) (y : B) :
    last (A := A) f z (x ⊗ₜ[k] y) = x ⊗ₜ[k] f z y :=
  TensorProduct.map_tmul (LinearMap.id : A →ₗ[k] A) (f z) _ _

def l : Λ →ₗ[k] X.U →ₗ[k] X.U := first (B := X.R) X.shiftL
def r : Λ →ₗ[k] X.U →ₗ[k] X.U := last (A := X.L) X.shiftR

def l₂ : Λ →ₗ[k] X.V →ₗ[k] X.V := first (B := X.C ⊗[k] X.R) X.shiftL
def r₂ : Λ →ₗ[k] X.V →ₗ[k] X.V := last (A := X.L) (last (A := X.C) X.shiftR)

theorem l_pure (z : Λ) (x : X.L) (y : X.R) :
    X.l z (x ⊗ₜ[k] y) = X.shiftL z x ⊗ₜ[k] y := first_pure _ _ _ _

theorem r_pure (z : Λ) (x : X.L) (y : X.R) :
    X.r z (x ⊗ₜ[k] y) = x ⊗ₜ[k] X.shiftR z y := last_pure _ _ _ _

theorem l₂_pure (z : Λ) (x : X.L) (a : X.C) (y : X.R) :
    X.l₂ z (x ⊗ₜ[k] (a ⊗ₜ[k] y)) = X.shiftL z x ⊗ₜ[k] (a ⊗ₜ[k] y) :=
  first_pure _ _ _ _

theorem r₂_pure (z : Λ) (x : X.L) (a : X.C) (y : X.R) :
    X.r₂ z (x ⊗ₜ[k] (a ⊗ₜ[k] y)) = x ⊗ₜ[k] (a ⊗ₜ[k] X.shiftR z y) := by
  rw [r₂, last_pure, last_pure]

def toAction {A : Type*} [AddCommGroup A] [Module k A] (f : Λ →ₗ[k] A →ₗ[k] A) :
    Λ →+ (A →+ A) where
  toFun z := (f z).toAddMonoidHom
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    change f 0 x = 0
    rw [map_zero, LinearMap.zero_apply]
  map_add' z t := by
    apply AddMonoidHom.ext
    intro x
    change f (z+t) x = f z x + f t x
    rw [map_add, LinearMap.add_apply]

def act : Actions Λ X.U where
  L := toAction (k := k) (A := X.U) X.l
  R := toAction (k := k) (A := X.U) X.r
  ll z t u := by
    change X.l z (X.l t u) = X.l (z*t) u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [l_pure, l_pure, l_pure]
      have h : X.shiftL z (X.shiftL t x) = X.shiftL (z*t) x :=
        Subtype.ext (mul_assoc z t x.val).symm
      rw [h]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  rr z t u := by
    change X.r t (X.r z u) = X.r (z*t) u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [r_pure, r_pure, r_pure]
      have h : X.shiftR t (X.shiftR z y) = X.shiftR (z*t) y :=
        Subtype.ext (mul_assoc y.val z t)
      rw [h]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  lr z t u := by
    change X.l z (X.r t u) = X.r t (X.l z u)
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rw [r_pure, l_pure, l_pure, r_pure]
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

theorem scalar : BalancedModel.Scalars k X.act where
  left c u := by
    change X.l (algebraMap k Λ c) u = c • u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [l_pure, TensorProduct.smul_tmul']
      have h : X.shiftL (algebraMap k Λ c) x = c • x :=
        Subtype.ext (Algebra.smul_def c x.val).symm
      rw [h]
    | add u v hu hv => rw [map_add, hu, hv, smul_add]
  right c u := by
    change X.r (algebraMap k Λ c) u = c • u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [r_pure, ← TensorProduct.tmul_smul]
      have h : X.shiftR (algebraMap k Λ c) y = c • y :=
        Subtype.ext ((Algebra.commutes c y.val).symm.trans (Algebra.smul_def c y.val).symm)
      rw [h]
    | add u v hu hv => rw [map_add, hu, hv, smul_add]

theorem left₁ (z : Λ) (u : X.U) : X.d₁ (X.l z u) = z * X.d₁ u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [l_pure, d₁_pure, d₁_pure]
    exact mul_assoc z x.val y.val
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, mul_add]

theorem right₁ (z : Λ) (u : X.U) : X.d₁ (X.r z u) = X.d₁ u * z := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [r_pure, d₁_pure, d₁_pure]
    exact (mul_assoc x.val y.val z).symm
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, add_mul]

/-- Concatenation of xhy and zhw has middle factor yz ∈ eΛe. -/
def product : X.U →ₗ[k] X.U →ₗ[k] X.V :=
  let join : (X.R ⊗[k] X.U) →ₗ[k] (X.C ⊗[k] X.R) :=
    (TensorProduct.map (TensorProduct.lift X.RL) (LinearMap.id : X.R →ₗ[k] X.R)).comp
      (TensorProduct.assoc k X.R X.L X.R).symm.toLinearMap
  TensorProduct.curry ((TensorProduct.map (LinearMap.id : X.L →ₗ[k] X.L) join).comp
    (TensorProduct.assoc k X.L X.R X.U).toLinearMap)

theorem product_pure (x : X.L) (y : X.R) (z : X.L) (w : X.R) :
    X.product (x ⊗ₜ[k] y) (z ⊗ₜ[k] w) = x ⊗ₜ[k] (X.RL y z ⊗ₜ[k] w) := by
  simp only [product, TensorProduct.curry_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.assoc_symm_tmul, TensorProduct.lift.tmul]

theorem left₂ (z : Λ) (v : X.V) : X.d₂ (X.l₂ z v) = X.l z (X.d₂ v) := by
  refine X.span2 (fun v => X.d₂ (X.l₂ z v) = X.l z (X.d₂ v)) (by simp) ?_ ?_ v
  · intro x a y hx ha ha' hy
    let u : X.L := ⟨x,hx⟩
    let c : X.C := ⟨a,ha',ha⟩
    let w : X.R := ⟨y,hy⟩
    change X.d₂ (X.l₂ z (X.double u.val c.val w.val)) =
      X.l z (X.d₂ (X.double u.val c.val w.val))
    rw [double_pure, l₂_pure, d₂_pure, d₂_pure, map_sub, l_pure, l_pure]
    have h : X.LC (X.shiftL z u) c = X.shiftL z (X.LC u c) :=
      Subtype.ext (mul_assoc z u.val c.val)
    rw [h]
  · intro u w hu hw
    rw [map_add, map_add, hu, hw, map_add, map_add]

theorem right₂ (z : Λ) (v : X.V) : X.d₂ (X.r₂ z v) = X.r z (X.d₂ v) := by
  refine X.span2 (fun v => X.d₂ (X.r₂ z v) = X.r z (X.d₂ v)) (by simp) ?_ ?_ v
  · intro x a y hx ha ha' hy
    let u : X.L := ⟨x,hx⟩
    let c : X.C := ⟨a,ha',ha⟩
    let w : X.R := ⟨y,hy⟩
    change X.d₂ (X.r₂ z (X.double u.val c.val w.val)) =
      X.r z (X.d₂ (X.double u.val c.val w.val))
    rw [double_pure, r₂_pure, d₂_pure, d₂_pure, map_sub, r_pure, r_pure]
    have h : X.CR c (X.shiftR z w) = X.shiftR z (X.CR c w) :=
      Subtype.ext (mul_assoc c.val w.val z).symm
    rw [h]
  · intro u w hu hw
    rw [map_add, map_add, hu, hw, map_add, map_add]

theorem leibniz (u v : X.U) :
    X.d₂ (X.product u v) = X.l (X.d₁ u) v - X.r (X.d₁ v) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u w hu hw =>
    rw [map_add, LinearMap.add_apply, map_add, hu, hw, map_add, map_add,
      LinearMap.add_apply, map_add]
    abel
  | tmul x y =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw =>
      rw [map_add, map_add, hv, hw, map_add, map_add, map_add, LinearMap.add_apply]
      abel
    | tmul z w =>
      rw [product_pure, d₂_pure, d₁_pure, d₁_pure, l_pure, r_pure]
      have h : X.LC x (X.RL y z) = X.shiftL (x.val * y.val) z :=
        Subtype.ext (mul_assoc x.val y.val z.val).symm
      have h' : X.CR (X.RL y z) w = X.shiftR (z.val * w.val) y :=
        Subtype.ext (mul_assoc y.val z.val w.val)
      rw [h, h']

/-- The actual three-term fragment of the word construction. -/
def fragment : Fragment k Λ X.U X.V where
  act := X.act
  scalar := X.scalar
  d₁ := X.d₁
  d₂ := X.d₂
  L₂ := X.l₂
  R₂ := X.r₂
  product := X.product
  dd := X.dd
  left₁ := X.left₁
  right₁ := X.right₁
  left₂ := X.left₂
  right₂ := X.right₂
  leibniz := X.leibniz

/-- The degree −1 quotient is literally the one used by the truncation. -/
abbrev D := X.fragment.D
abbrev π := X.fragment.π
abbrev bd := X.fragment.bd

def presentation : WordPresentation Λ X.U X.V X.D X.e where
  word := X.word
  doubleWord := X.double
  d := X.d₂.toAddMonoidHom
  π := X.π.toAddMonoidHom
  onto := X.fragment.π_surjective
  truncation := X.fragment.π_zero
  span1 := X.span1
  span2 := X.span2
  differential := X.d₂_word

theorem π_d₂ (v : X.V) : X.π (X.d₂ v) = 0 := X.fragment.π_d₂ v

theorem balance (x : X.L) (a : X.C) (y : X.R) :
    X.π (X.LC x a ⊗ₜ[k] y) = X.π (x ⊗ₜ[k] X.CR a y) := by
  have h := X.π_d₂ (x ⊗ₜ[k] (a ⊗ₜ[k] y))
  rw [X.d₂_pure, map_sub] at h
  exact sub_eq_zero.mp h

theorem bd_pure (x : X.L) (y : X.R) :
    X.bd (X.π (x ⊗ₜ[k] y)) = x.val * y.val := X.d₁_pure _ _

def h : X.U := X.word X.e X.e

theorem dh : X.d₁ X.h = X.e := (X.d₁_word X.e X.e X.he X.he).trans X.he

/-- Linear descent along the boundary quotient. -/
def descend {A B N : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup N] [Module k N] (G : Fragment k Λ A B)
    (f : A →ₗ[k] N) (hf : ∀ v, f (G.d₂ v) = 0) : G.D →ₗ[k] N :=
  (LinearMap.range G.d₂).liftQ f (by
    rintro _ ⟨v,rfl⟩
    exact hf v)

/-- The defining universal property of Λe ⊗_{eΛe} eΛ as a k-module.
The target is arbitrary. We do not use a commutative-corner hypothesis. -/
theorem balanced_tensor {N : Type*} [AddCommGroup N] [Module k N]
    (f : X.L →ₗ[k] X.R →ₗ[k] N) :
    (∃! g : X.D →ₗ[k] N, ∀ (x : X.L) (y : X.R), g (X.π (x ⊗ₜ[k] y)) = f x y) ↔
      ∀ (x : X.L) (a : X.C) (y : X.R), f (X.LC x a) y = f x (X.CR a y) := by
  constructor
  · rintro ⟨g,hg,_⟩ x a y
    rw [← hg, ← hg, X.balance]
  · intro h
    let F := TensorProduct.lift f
    have hF : ∀ v, F (X.d₂ v) = 0 := by
      intro v
      refine X.span2 (fun w => F (X.d₂ w) = 0) (by simp) ?_ ?_ v
      · intro x a y hx ha ha' hy
        let l : X.L := ⟨x, hx⟩
        let c : X.C := ⟨a, ha', ha⟩
        let r : X.R := ⟨y, hy⟩
        change F (X.d₂ (X.double l.val c.val r.val)) = 0
        rw [X.double_pure, X.d₂_pure, map_sub]
        simp only [F, TensorProduct.lift.tmul, h, sub_self]
      · intro u w hu hw
        rw [map_add, map_add, hu, hw, zero_add]
    let g := descend X.fragment F hF
    have hg : ∀ (x : X.L) (y : X.R), g (X.π (x ⊗ₜ[k] y)) = f x y := by
      intro x y
      change TensorProduct.lift f (x ⊗ₜ[k] y) = f x y
      rw [TensorProduct.lift.tmul]
    refine ⟨g, hg, ?_⟩
    intro g' hg'
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := X.fragment.π_surjective w
    change g' (X.π v) = g (X.π v)
    induction v using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul x y => exact (hg' x y).trans (hg x y).symm
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

theorem l_word (z x y : Λ) : X.l z (X.word x y) = X.word (z*x) y := by
  rw [word, l_pure, word]
  have h : X.shiftL z (X.cutL x) = X.cutL (z*x) :=
    Subtype.ext (mul_assoc z x X.e).symm
  rw [h]

theorem r_word (z x y : Λ) : X.r z (X.word x y) = X.word x (y*z) := by
  rw [word, r_pure, word]
  have h : X.shiftR z (X.cutR y) = X.cutR (y*z) :=
    Subtype.ext (mul_assoc X.e y z)
  rw [h]

theorem eh : X.l X.e X.h = X.h := by rw [h, l_word, X.he]

theorem he_right : X.r X.e X.h = X.h := by rw [h, r_word, X.he]

theorem xhy (x y : Λ) : X.r y (X.l x X.h) = X.word x y := by
  rw [h, l_word, r_word, word, word]
  have hl : X.cutL (x * X.e) = X.cutL x := X.cutL_fixed (X.cutL x)
  have hr : X.cutR (X.e * y) = X.cutR y := X.cutR_fixed (X.cutR y)
  rw [hl, hr]

theorem xhahy (x a y : Λ) : X.product (X.word x a) (X.word X.e y) = X.double x a y := by
  rw [word, word, product_pure, double]
  have hc : X.RL (X.cutR a) (X.cutL X.e) = X.cutC a := by
    apply Subtype.ext
    change X.e * a * (X.e * X.e) = X.e * a * X.e
    rw [X.he]
  rw [hc]

/-- Instantiate the earlier presentation-based computation without
supplying any spanning or balancing premises. -/
def balancedModel : BalancedModel X.fragment.quotientAction X.bd.toAddMonoidHom X.e :=
  X.presentation.asBalanced X.fragment.quotientAction X.bd.toAddMonoidHom
    X.d₁_word (fun z x y _ _ => congrArg X.π (X.l_word z x y))
    (fun z x y _ _ => congrArg X.π (X.r_word z x y))

/-- H⁰ of the constructed fragment is Λ/ΛeΛ: the canonical projection
kills e and its kernel consists exactly of sums of xey. -/
theorem quotientBy : BalancedModel.QuotientBy X.fragment.q X.e where
  idem := X.he
  kills := (X.fragment.q_zero _).mpr ⟨X.h, X.dh⟩
  onto := X.fragment.q_surjective
  sums P h₀ hp ha z hz := by
    obtain ⟨u, rfl⟩ := (X.fragment.q_zero z).mp hz
    refine X.span1 (fun w => P (X.d₁ w)) (by simp only [map_zero]; exact h₀) ?_ ?_ u
    · intro x y hx hy
      rw [X.d₁_word _ _ hx hy]
      exact (show x * X.e * y = x*y by rw [hx]) ▸ hp x y
    · intro v w hv hw
      rw [map_add]
      exact ha _ _ hv hw

/-- The two ways to build the crossed extension agree literally on all
data (the laws live in Prop). -/
theorem extension_eq :
    X.balancedModel.toExtension X.quotientBy X.fragment.quotientScalars =
      X.fragment.extension := by
  rfl

end IdempotentWords
end HigherReconstruction
end

#print axioms HigherReconstruction.IdempotentWords.span1
#print axioms HigherReconstruction.IdempotentWords.span2
#print axioms HigherReconstruction.IdempotentWords.d₁_word
#print axioms HigherReconstruction.IdempotentWords.d₂_word
#print axioms HigherReconstruction.IdempotentWords.dd
#print axioms HigherReconstruction.IdempotentWords.product_pure
#print axioms HigherReconstruction.IdempotentWords.leibniz
#print axioms HigherReconstruction.IdempotentWords.fragment
#print axioms HigherReconstruction.IdempotentWords.presentation
#print axioms HigherReconstruction.IdempotentWords.balanced_tensor
#print axioms HigherReconstruction.IdempotentWords.bd_pure
#print axioms HigherReconstruction.IdempotentWords.dh
#print axioms HigherReconstruction.IdempotentWords.eh
#print axioms HigherReconstruction.IdempotentWords.he_right
#print axioms HigherReconstruction.IdempotentWords.xhy
#print axioms HigherReconstruction.IdempotentWords.xhahy
#print axioms HigherReconstruction.IdempotentWords.balancedModel
#print axioms HigherReconstruction.IdempotentWords.quotientBy
#print axioms HigherReconstruction.IdempotentWords.extension_eq

