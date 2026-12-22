import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Crossed extensions and the representative in §5.4

Source: Reconstruction_of_Hypersurfaces.tex, 15 Dec revision, lines 2396–2443.

* Pointwise: the two parenthesizations give a cycle; the Peiffer identity
  cancels the defect of the Hochschild differential. An explicit formula
  compares simultaneous changes of the lifts, without multiplicativity.
* BalancedModel: derive Peiffer and equivariance from generators and balancing.
* PeifferLinear.Extension: over a field construct the unital linear choices;
  prove that γ is normalized and defines a choice-independent class in
  the full algebraic bar quotient Z³/im δ² with coefficients in ker ∂.
* PeifferTest: compute a zero and a nonzero class over a common coordinate
  presentation to test the signs and distinguish cocycles from classes.

This file isolates the algebra after presentation of the two-term model.
It does not assume that every example is geometric, prove a dg localization
comparison, or identify [γ] with the transferred A∞ class.
-/

namespace HigherReconstruction

section Peiffer

variable {A Λ D : Type*} [Ring A] [Ring Λ] [AddCommGroup D]

/-- Additive left and right actions, with the particular laws needed in §5.4. -/
structure Actions (Λ D : Type*) [Ring Λ] [AddCommGroup D] where
  L : Λ →+ (D →+ D)
  R : Λ →+ (D →+ D)
  ll (a b : Λ) (u : D) : L a (L b u) = L (a * b) u
  rr (a b : Λ) (u : D) : R b (R a u) = R (a * b) u
  lr (a b : Λ) (u : D) : L a (R b u) = R b (L a u)

/-- A section is deliberately not required to be multiplicative. -/
def gamma (act : Actions Λ D) (σ : A → Λ) (v : A → A → D)
    (a b c : A) : D :=
  act.L (σ a) (v b c) - v (a*b) c + v a (b*c) - act.R (σ c) (v a b)

theorem boundary_gamma (act : Actions Λ D) (boundary : D →+ Λ)
    (σ : A → Λ) (v : A → A → D)
    (left : ∀ x y, boundary (act.L x y) = x * boundary y)
    (right : ∀ x y, boundary (act.R x y) = boundary y * x)
    (defect : ∀ a b, boundary (v a b) = σ a * σ b - σ (a*b))
    (a b c : A) : boundary (gamma act σ v a b c) = 0 := by
  simp only [gamma, map_sub, map_add, left, right, defect, mul_sub, sub_mul, mul_assoc]
  abel

def delta3 (act : Actions Λ D) (σ : A → Λ) (g : A → A → A → D)
    (a b c d : A) : D :=
  act.L (σ a) (g b c d) - g (a*b) c d + g a (b*c) d - g a b (c*d) +
    act.R (σ d) (g a b c)

theorem delta_gamma_remainder (act : Actions Λ D) (σ : A → Λ)
    (v : A → A → D) (a b c d : A) :
    delta3 act σ (gamma act σ v) a b c d =
      act.L (σ a * σ b - σ (a*b)) (v c d) -
        act.R (σ c * σ d - σ (c*d)) (v a b) := by
  simp only [gamma, delta3, map_sub, map_add, AddMonoidHom.sub_apply,
    act.ll, act.rr, act.lr, mul_assoc]
  abel

theorem cocycle_gamma (act : Actions Λ D) (boundary : D →+ Λ)
    (σ : A → Λ) (v : A → A → D)
    (defect : ∀ a b, boundary (v a b) = σ a * σ b - σ (a*b))
    (peiffer : ∀ u w, act.L (boundary u) w = act.R (boundary w) u)
    (a b c d : A) : delta3 act σ (gamma act σ v) a b c d = 0 := by
  rw [delta_gamma_remainder, ← defect a b, ← defect c d, peiffer, sub_self]

/-! ## Descent and change of sections

These identities are pointwise in the inputs. Working with arbitrary functions
rather than linear maps here gives slightly stronger identities; the manuscript's
(linear, normalized) data will provide them by restriction. No multiplicativity
of the section is available. -/

/-- A boundary acts by zero on either side of a cycle.
This is what lets the coefficient actions descend to the quotient. -/
theorem peiffer_annihilates_kernel (act : Actions Λ D) (boundary : D →+ Λ)
    (peiffer : ∀ u w, act.L (boundary u) w = act.R (boundary w) u)
    (u b : D) (hb : boundary b = 0) :
    act.L (boundary u) b = 0 ∧ act.R (boundary u) b = 0 := by
  constructor
  · rw [peiffer, hb, map_zero, AddMonoidHom.zero_apply]
  · rw [← peiffer b u, hb, map_zero, AddMonoidHom.zero_apply]

/-- Changing a lift of a quotient element does not affect its action on the kernel. -/
theorem kernel_action_independent (act : Actions Λ D) (boundary : D →+ Λ)
    (peiffer : ∀ u w, act.L (boundary u) w = act.R (boundary w) u)
    (b : D) (hb : boundary b = 0) (x y : Λ)
    (hxy : ∃ u, boundary u = x - y) :
    act.L x b = act.L y b ∧ act.R x b = act.R y b := by
  obtain ⟨u, hu⟩ := hxy
  have h := peiffer_annihilates_kernel act boundary peiffer u b hb
  rw [hu, map_sub, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply] at h
  exact ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩

/-- The Hochschild differential in degree 2, before checking that
the values are in the submodule ker(boundary). -/
def delta2 (act : Actions Λ D) (σ : A → Λ) (w : A → A → D)
    (a b c : A) : D := gamma act σ w a b c

/-- A second lift of the same defect differs by a kernel-valued two-cochain;
the resulting two representatives differ by its Hochschild coboundary. -/
theorem change_defect_lift (act : Actions Λ D) (boundary : D →+ Λ)
    (σ : A → Λ) (v v' : A → A → D)
    (defect : ∀ a b, boundary (v a b) = σ a * σ b - σ (a*b))
    (defect' : ∀ a b, boundary (v' a b) = σ a * σ b - σ (a*b)) :
    (∀ a b, boundary (v' a b - v a b) = 0) ∧
    (∀ a b c, gamma act σ v' a b c - gamma act σ v a b c =
      delta2 act σ (fun x y => v' x y - v x y) a b c) := by
  constructor
  · intro a b
    rw [map_sub, defect', defect, sub_self]
  · intro a b c
    simp only [delta2, gamma, map_sub]
    abel

/-- The mixed differential required when the left and right sections differ. -/
def mixed2 (act : Actions Λ D) (τ σ : A → Λ) (u : A → A → D)
    (a b c : A) : D :=
  act.L (τ a) (u b c) - u (a*b) c + u a (b*c) - act.R (σ c) (u a b)

/-- The correction under a change τ−σ = boundary ∘ r of the lifts into Λ. -/
def correction (act : Actions Λ D) (τ σ : A → Λ) (r : A → D) (a b : A) : D :=
  act.L (τ a) (r b) - r (a*b) + act.R (σ b) (r a)

theorem mixed_correction (act : Actions Λ D) (τ σ : A → Λ)
    (r : A → D) (a b c : A) :
    mixed2 act τ σ (correction act τ σ r) a b c =
      act.L (τ a * τ b - τ (a*b)) (r c) -
      act.R (σ b * σ c - σ (b*c)) (r a) := by
  simp only [mixed2, correction, map_sub, map_add, AddMonoidHom.sub_apply,
    act.ll, act.rr, act.lr, mul_assoc]
  abel

def correctedLift (act : Actions Λ D) (τ σ : A → Λ) (r : A → D) (v : A → A → D)
    (a b : A) : D :=
  v a b + correction act τ σ r a b

theorem corrected_defect (act : Actions Λ D) (boundary : D →+ Λ)
    (τ σ : A → Λ) (r : A → D) (v : A → A → D)
    (left : ∀ x y, boundary (act.L x y) = x * boundary y)
    (right : ∀ x y, boundary (act.R x y) = boundary y * x)
    (defect : ∀ a b, boundary (v a b) = σ a * σ b - σ (a*b))
    (change : ∀ a, boundary (r a) = τ a - σ a)
    (a b : A) : boundary (correctedLift act τ σ r v a b) =
      τ a * τ b - τ (a*b) := by
  simp only [correctedLift, correction, map_add, map_sub, left, right, defect, change,
    mul_sub, sub_mul]
  abel

/-- Correcting the defect lift along a change of section actually fixes γ,
not merely its class. -/
theorem gamma_corrected (act : Actions Λ D) (boundary : D →+ Λ)
    (τ σ : A → Λ) (r : A → D) (v : A → A → D)
    (left : ∀ x y, boundary (act.L x y) = x * boundary y)
    (right : ∀ x y, boundary (act.R x y) = boundary y * x)
    (defect : ∀ a b, boundary (v a b) = σ a * σ b - σ (a*b))
    (change : ∀ a, boundary (r a) = τ a - σ a)
    (peiffer : ∀ u w, act.L (boundary u) w = act.R (boundary w) u)
    (a b c : A) :
    gamma act τ (correctedLift act τ σ r v) a b c = gamma act σ v a b c := by
  let w := correctedLift act τ σ r v
  have hw : ∀ i j, boundary (w i j) = τ i * τ j - τ (i*j) :=
    corrected_defect act boundary τ σ r v left right defect change
  have difference :
      gamma act τ w a b c - gamma act σ v a b c =
        mixed2 act τ σ (correction act τ σ r) a b c +
        act.L (τ a - σ a) (v b c) - act.R (τ c - σ c) (w a b) := by
    simp only [gamma, w, correctedLift, mixed2, map_add, map_sub, AddMonoidHom.sub_apply]
    abel
  apply sub_eq_zero.mp
  change gamma act τ w a b c - gamma act σ v a b c = 0
  rw [difference, mixed_correction, ← hw a b, ← defect b c, ← change a, ← change c,
    peiffer (w a b) (r c), peiffer (r a) (v b c)]
  abel

/-- Explicit coboundary under simultaneous changes of the two sections.
For linear sections over a field the choice of r can be made linear by
splitting D → im(boundary); construction of that splitting is not needed here. -/
theorem gamma_independence (act : Actions Λ D) (boundary : D →+ Λ)
    (τ σ : A → Λ) (r : A → D) (v v' : A → A → D)
    (left : ∀ x y, boundary (act.L x y) = x * boundary y)
    (right : ∀ x y, boundary (act.R x y) = boundary y * x)
    (defect : ∀ a b, boundary (v a b) = σ a * σ b - σ (a*b))
    (defect' : ∀ a b, boundary (v' a b) = τ a * τ b - τ (a*b))
    (change : ∀ a, boundary (r a) = τ a - σ a)
    (peiffer : ∀ u w, act.L (boundary u) w = act.R (boundary w) u) :
    ∃ w : A → A → D, (∀ a b, boundary (w a b) = 0) ∧
      ∀ a b c, gamma act τ v' a b c - gamma act σ v a b c =
        delta2 act τ w a b c := by
  have h := change_defect_lift act boundary τ (correctedLift act τ σ r v) v'
    (corrected_defect act boundary τ σ r v left right defect change) defect'
  refine ⟨fun a b => v' a b - correctedLift act τ σ r v a b, h.1, ?_⟩
  intro a b c
  rw [← h.2 a b c, gamma_corrected act boundary τ σ r v left right defect change peiffer]

/-! ## What is required of the balanced-tensor model

The following is a presentation interface, not a claim that a geometric
derived quotient has already been compared with this presentation. Its fields
are the generator rules for Λe ⊗_{eΛe} eΛ used by the calculation. -/

structure BalancedModel (act : Actions Λ D) (boundary : D →+ Λ) (e : Λ) where
  tensor : Λ → Λ → D
  span : ∀ P : D → Prop, P 0 →
    (∀ x y, x * e = x → e * y = y → P (tensor x y)) →
    (∀ u v, P u → P v → P (u+v)) → ∀ u, P u
  mult : ∀ x y, x * e = x → e * y = y → boundary (tensor x y) = x*y
  left : ∀ z x y, x * e = x → e * y = y → act.L z (tensor x y) = tensor (z*x) y
  right : ∀ z x y, x * e = x → e * y = y → act.R z (tensor x y) = tensor x (y*z)
  balance : ∀ x c y, x * e = x → e * c = c → c * e = c → e * y = y →
    tensor (x*c) y = tensor x (c*y)

namespace BalancedModel

variable {act : Actions Λ D} {boundary : D →+ Λ} {e : Λ}
  (m : BalancedModel act boundary e)
include m

theorem left_boundary (z : Λ) (u : D) :
    boundary (act.L z u) = z * boundary u := by
  refine m.span (fun v => boundary (act.L z v) = z * boundary v) ?_ ?_ ?_ u
  · simp
  · intro x y hx hy
    rw [m.left z x y hx hy,
        m.mult (z*x) y (by rw [mul_assoc, hx]) hy, m.mult x y hx hy, mul_assoc]
  · intro x y hx hy
    rw [map_add, map_add, map_add, hx, hy, mul_add]

theorem right_boundary (z : Λ) (u : D) :
    boundary (act.R z u) = boundary u * z := by
  refine m.span (fun v => boundary (act.R z v) = boundary v * z) ?_ ?_ ?_ u
  · simp
  · intro x y hx hy
    rw [m.right z x y hx hy,
        m.mult x (y*z) hx (by rw [← mul_assoc, hy]), m.mult x y hx hy, mul_assoc]
  · intro x y hx hy
    rw [map_add, map_add, map_add, hx, hy, add_mul]

/-- On pure tensors the common middle coefficient y*z belongs to eΛe.
Balancing moves it from the first factor to the second. -/
theorem peiffer (u v : D) : act.L (boundary u) v = act.R (boundary v) u := by
  refine m.span (fun s => act.L (boundary s) v = act.R (boundary v) s) ?_ ?_ ?_ u
  · simp
  · intro x y hx hy
    refine m.span (fun s => act.L (boundary (m.tensor x y)) s =
        act.R (boundary s) (m.tensor x y)) ?_ ?_ ?_ v
    · simp
    · intro z w hz hw
      rw [m.mult x y hx hy, m.mult z w hz hw,
        m.left (x*y) z w hz hw, m.right (z*w) x y hx hy,
        mul_assoc x y z, ← mul_assoc y z w]
      exact m.balance x (y*z) w hx (by rw [← mul_assoc, hy]) (by rw [mul_assoc, hz]) hw
    · intro a b ha hb
      simp only [map_add, AddMonoidHom.add_apply, ha, hb]
  · intro a b ha hb
    simp only [map_add, AddMonoidHom.add_apply, ha, hb]

/-- Distinguish the associative crossed-extension product from the
zero degree-(−2) product in the two-term dg algebra. -/
theorem crossed_associative (u v w : D) :
    act.L (boundary (act.L (boundary u) v)) w =
      act.L (boundary u) (act.L (boundary v) w) := by
  rw [m.left_boundary, act.ll]

theorem representative (σ : A → Λ) (v : A → A → D)
    (defect : ∀ a b, boundary (v a b) = σ a * σ b - σ (a*b)) :
    (∀ a b c, boundary (gamma act σ v a b c) = 0) ∧
      ∀ a b c d, delta3 act σ (gamma act σ v) a b c d = 0 :=
  ⟨boundary_gamma act boundary σ v m.left_boundary m.right_boundary defect,
    cocycle_gamma act boundary σ v defect m.peiffer⟩

end BalancedModel

end Peiffer

end HigherReconstruction

/-! ## A genuinely nonzero test and a zero control

Take Λ = k[t]/t³ and A = k[t]/t² in explicit coordinates. Both examples
have the same Λ, A, D, boundary, kernel coefficient module, σ and v. Only
the left action of t on the lift of t² depends on the parameter b.
The computation works over every nontrivial commutative base ring k.
This is not an asserted geometric realization. -/

namespace HigherReconstruction.PeifferTest

variable {k : Type*} [CommRing k]

/-- Constant and linear coefficients of a truncated polynomial. -/
def Dual (k : Type*) := k × k

/-- Constant, linear and quadratic coefficients of a truncated polynomial. -/
def Cubic (k : Type*) := k × k × k

instance : AddCommGroup (Dual k) := inferInstanceAs (AddCommGroup (k × k))
instance : AddCommGroup (Cubic k) := inferInstanceAs (AddCommGroup (k × k × k))

def dual (a b : k) : Dual k := (a, b)
def cubic (a b c : k) : Cubic k := (a, b, c)

instance : One (Dual k) := ⟨dual 1 0⟩
instance : One (Cubic k) := ⟨cubic 1 0 0⟩

instance : Mul (Dual k) := ⟨fun x y =>
  dual (x.1 * y.1) (x.1 * y.2 + x.2 * y.1)⟩

instance : Mul (Cubic k) := ⟨fun x y =>
  cubic (x.1 * y.1)
    (x.1 * y.2.1 + x.2.1 * y.1)
    (x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)⟩

@[simp] theorem dual_zero : (0 : Dual k) = dual 0 0 := rfl
@[simp] theorem cubic_zero : (0 : Cubic k) = cubic 0 0 0 := rfl
@[simp] theorem dual_one : (1 : Dual k) = dual 1 0 := rfl
@[simp] theorem cubic_one : (1 : Cubic k) = cubic 1 0 0 := rfl

@[simp] theorem dual_add (a b c d : k) :
    dual a b + dual c d = dual (a+c) (b+d) := rfl
@[simp] theorem dual_sub (a b c d : k) :
    dual a b - dual c d = dual (a-c) (b-d) := rfl
@[simp] theorem dual_mul (a b c d : k) :
    dual a b * dual c d = dual (a*c) (a*d+b*c) := rfl
@[simp] theorem cubic_add (a b c d e f : k) :
    cubic a b c + cubic d e f = cubic (a+d) (b+e) (c+f) := rfl
@[simp] theorem cubic_sub (a b c d e f : k) :
    cubic a b c - cubic d e f = cubic (a-d) (b-e) (c-f) := rfl
@[simp] theorem cubic_mul (a b c d e f : k) :
    cubic a b c * cubic d e f = cubic (a*d) (a*e+b*d) (a*f+b*e+c*d) := rfl

omit [CommRing k] in
theorem dual_eta (a : Dual k) : a = dual a.1 a.2 := rfl
omit [CommRing k] in
theorem cubic_eta (a : Cubic k) : a = cubic a.1 a.2.1 a.2.2 := rfl

omit [CommRing k] in
private theorem dual_eq (a b c d : k) : dual a b = dual c d ↔ a = c ∧ b = d :=
  by change (a, b) = (c, d) ↔ _; simp only [Prod.mk.injEq]
omit [CommRing k] in
private theorem cubic_eq (a b c d e f : k) :
    cubic a b c = cubic d e f ↔ a = d ∧ b = e ∧ c = f := by
  change (a, b, c) = (d, e, f) ↔ _
  simp only [Prod.mk.injEq]

instance : CommRing (Dual k) where
  zero_mul x := by rw [dual_eta x]; simp
  mul_zero x := by rw [dual_eta x]; simp
  one_mul x := by rw [dual_eta x]; simp
  mul_one x := by rw [dual_eta x]; simp
  mul_assoc x y z := by
    rw [dual_eta x, dual_eta y, dual_eta z]
    simp only [dual_mul, dual_eq]
    constructor <;> ring
  left_distrib x y z := by
    rw [dual_eta x, dual_eta y, dual_eta z]
    simp only [dual_mul, dual_add, dual_eq]
    constructor <;> ring
  right_distrib x y z := by
    rw [dual_eta x, dual_eta y, dual_eta z]
    simp only [dual_mul, dual_add, dual_eq]
    constructor <;> ring
  mul_comm x y := by
    rw [dual_eta x, dual_eta y]
    simp only [dual_mul, dual_eq]
    constructor <;> ring

instance : CommRing (Cubic k) where
  zero_mul x := by rw [cubic_eta x]; simp
  mul_zero x := by rw [cubic_eta x]; simp
  one_mul x := by rw [cubic_eta x]; simp
  mul_one x := by rw [cubic_eta x]; simp
  mul_assoc x y z := by
    rw [cubic_eta x, cubic_eta y, cubic_eta z]
    simp only [cubic_mul, cubic_eq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  left_distrib x y z := by
    rw [cubic_eta x, cubic_eta y, cubic_eta z]
    simp only [cubic_mul, cubic_add, cubic_eq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  right_distrib x y z := by
    rw [cubic_eta x, cubic_eta y, cubic_eta z]
    simp only [cubic_mul, cubic_add, cubic_eq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  mul_comm x y := by
    rw [cubic_eta x, cubic_eta y]
    simp only [cubic_mul, cubic_eq]
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Coordinates on D are the coefficients of e and f. -/
def bd : (k × k) →+ Cubic k where
  toFun u := cubic 0 0 u.1
  map_zero' := rfl
  map_add' x y := by change cubic 0 0 (x.1+y.1) = cubic 0 0 x.1 + cubic 0 0 y.1; simp

def section₀ : Dual k →+ Cubic k where
  toFun x := cubic x.1 x.2 0
  map_zero' := rfl
  map_add' x y := by
    change cubic (x.1+y.1) (x.2+y.2) 0 = cubic x.1 x.2 0 + cubic y.1 y.2 0
    simp

def quotient₀ : Cubic k → Dual k := fun x => dual x.1 x.2.1

theorem quotient_section (x : Dual k) : quotient₀ (section₀ x) = x := rfl

theorem quotient_mul (x y : Cubic k) :
    quotient₀ (x * y) = quotient₀ x * quotient₀ y := rfl

theorem quotient_add (x y : Cubic k) :
    quotient₀ (x + y) = quotient₀ x + quotient₀ y := rfl

theorem quotient_kernel (x : Cubic k) :
    quotient₀ x = 0 ↔ ∃ u : k × k, bd u = x := by
  rw [cubic_eta x]
  change dual x.1 x.2.1 = dual 0 0 ↔ ∃ u : k × k, cubic 0 0 u.1 = cubic x.1 x.2.1 x.2.2
  simp only [dual_eq, cubic_eq]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨(x.2.2, 0), h.symm, h'.symm, rfl⟩
  · rintro ⟨_, h, h', _⟩
    exact ⟨h.symm, h'.symm⟩

theorem kernel_bd (u : k × k) : bd u = 0 ↔ u.1 = 0 := by
  change cubic 0 0 u.1 = cubic 0 0 0 ↔ _
  simp only [cubic_eq, true_and]

def defectLift (x y : Dual k) : k × k := (x.2 * y.2, 0)

theorem defect (x y : Dual k) :
    bd (defectLift x y) = section₀ x * section₀ y - section₀ (x*y) := by
  change cubic 0 0 (x.2 * y.2) =
    cubic x.1 x.2 0 * cubic y.1 y.2 0 - cubic (x.1*y.1) (x.1*y.2+x.2*y.1) 0
  simp

def t : Dual k := dual 0 1

theorem t_sq : (t : Dual k) * t = 0 := by simp [t]

theorem section_not_multiplicative [Nontrivial k] :
    section₀ (t : Dual k) * section₀ t ≠ section₀ (t * t) := by
  rw [t_sq, map_zero]
  change cubic (0:k) 1 0 * cubic 0 1 0 ≠ 0
  simp [cubic_eq]

/-- The parameter is the coefficient in t·e = b f. The right action
will always be given by b=0. -/
def op (b : k) : Cubic k →+ ((k × k) →+ (k × k)) where
  toFun x :=
    { toFun := fun u => (x.1 * u.1, x.1 * u.2 + b * x.2.1 * u.1)
      map_zero' := by
        change (x.1 * (0:k), x.1 * 0 + b * x.2.1 * 0) = (0,0)
        simp
      map_add' := by
        intro u v
        apply Prod.ext
        · exact mul_add x.1 u.1 v.1
        · change x.1 * (u.2+v.2) + b * x.2.1 * (u.1+v.1) =
            (x.1 * u.2 + b * x.2.1 * u.1) + (x.1 * v.2 + b * x.2.1 * v.1)
          ring }
  map_zero' := by
    apply AddMonoidHom.ext
    intro u
    change ((0:k) * u.1, 0 * u.2 + b * 0 * u.1) = (0,0)
    simp
  map_add' := by
    intro x y
    apply AddMonoidHom.ext
    intro u
    apply Prod.ext
    · exact add_mul x.1 y.1 u.1
    · change (x.1+y.1)*u.2 + b*(x.2.1+y.2.1)*u.1 =
        (x.1*u.2+b*x.2.1*u.1)+(y.1*u.2+b*y.2.1*u.1)
      ring

theorem op_apply (b : k) (x : Cubic k) (u : k × k) :
    op b x u = (x.1 * u.1, x.1 * u.2 + b * x.2.1 * u.1) := rfl

theorem op_mul (b : k) (x y : Cubic k) (u : k × k) :
    op b x (op b y u) = op b (x*y) u := by
  apply Prod.ext
  · exact (mul_assoc x.1 y.1 u.1).symm
  · change x.1*(y.1*u.2+b*y.2.1*u.1)+b*x.2.1*(y.1*u.1) =
      x.1*y.1*u.2 + b*(x.1*y.2.1+x.2.1*y.1)*u.1
    ring

theorem op_comm (b c : k) (x y : Cubic k) (u : k × k) :
    op b x (op c y u) = op c y (op b x u) := by
  apply Prod.ext
  · change x.1*(y.1*u.1) = y.1*(x.1*u.1)
    ring
  · change x.1*(y.1*u.2+c*y.2.1*u.1)+b*x.2.1*(y.1*u.1) =
      y.1*(x.1*u.2+b*x.2.1*u.1)+c*y.2.1*(x.1*u.1)
    ring

theorem op_unit (b : k) (u : k × k) : op b 1 u = u := by
  change ((1:k)*u.1, 1*u.2+b*0*u.1) = u
  simp

def actions (b : k) : Actions (Cubic k) (k × k) where
  L := op b
  R := op 0
  ll := op_mul b
  rr x y u := by rw [op_mul, mul_comm y x]
  lr := op_comm b 0

theorem op_equivariant (b : k) (x : Cubic k) (u : k × k) :
    bd (op b x u) = x * bd u := by
  change cubic 0 0 (x.1*u.1) = cubic x.1 x.2.1 x.2.2 * cubic 0 0 u.1
  simp

theorem op_bd (b : k) (u w : k × k) : op b (bd u) w = 0 := by
  change ((0:k)*w.1, 0*w.2+b*0*w.1) = (0,0)
  simp

theorem peiffer (b : k) (u w : k × k) :
    (actions b).L (bd u) w = (actions b).R (bd w) u :=
  (op_bd b u w).trans (op_bd 0 w u).symm

theorem op_on_kernel (b : k) (x : Cubic k) (u : k × k) (hu : bd u = 0) :
    op b x u = op 0 x u := by
  simp only [op_apply, (kernel_bd u).mp hu, mul_zero]

def rep (b : k) : Dual k → Dual k → Dual k → k × k :=
  gamma (actions b) section₀ defectLift

theorem rep_formula (b : k) (x y z : Dual k) :
    rep b x y z = (0, b * x.2 * y.2 * z.2) := by
  apply Prod.ext
  · change x.1*(y.2*z.2) - (x.1*y.2+x.2*y.1)*z.2 +
      x.2*(y.1*z.2+y.2*z.1) - z.1*(x.2*y.2) = 0
    ring
  · change x.1*0+b*x.2*(y.2*z.2) - 0 + 0 - (z.1*0+0*z.2*(x.2*y.2)) =
      b*x.2*y.2*z.2
    ring

theorem test_cycle (b : k) (x y z : Dual k) : bd (rep b x y z) = 0 :=
  boundary_gamma (actions b) bd section₀ defectLift (op_equivariant b)
    (fun a u => (op_equivariant 0 a u).trans (mul_comm a (bd u))) defect x y z

theorem test_cocycle (b : k) (x y z w : Dual k) :
    delta3 (actions b) section₀ (rep b) x y z w = 0 :=
  cocycle_gamma (actions b) bd section₀ defectLift defect (peiffer b) x y z w

theorem zero_control (x y z : Dual k) : rep 0 x y z = 0 := by
  rw [rep_formula]
  change ((0:k), 0*x.2*y.2*z.2) = (0,0)
  simp

theorem nonzero_at_t : rep (1:k) t t t = (0,1) := by
  rw [rep_formula]
  change ((0:k), 1*1*1*1) = (0,1)
  simp

/-- This hypothesis is weaker than bilinearity: only vanishing on
zero inputs is needed for the non-boundary test. -/
theorem coboundary_at_t (b : k) (w : Dual k → Dual k → k × k)
    (hker : ∀ x y, bd (w x y) = 0) (hx : ∀ y, w 0 y = 0) (hy : ∀ x, w x 0 = 0) :
    delta2 (actions b) section₀ w t t t = 0 := by
  simp only [delta2, gamma, t_sq, hx, hy, sub_zero, add_zero]
  change op b (section₀ t) (w t t) - op 0 (section₀ t) (w t t) = 0
  exact sub_eq_zero.mpr (op_on_kernel b _ _ (hker t t))

theorem test_not_coboundary [Nontrivial k] :
    ¬ ∃ w : Dual k → Dual k → k × k, (∀ x y, bd (w x y) = 0) ∧
      (∀ y, w 0 y = 0) ∧ (∀ x, w x 0 = 0) ∧
      (∀ x y z, rep 1 x y z = delta2 (actions 1) section₀ w x y z) := by
  rintro ⟨w, hker, hx, hy, h⟩
  have h0 := (h t t t).trans (coboundary_at_t 1 w hker hx hy)
  rw [nonzero_at_t] at h0
  exact one_ne_zero (congrArg Prod.snd h0)

end HigherReconstruction.PeifferTest

/-! ## The normalized linear representative and the degree-three bar quotient

The pointwise calculation above does not, on its own, construct a class of
*linear* cochains. Here we construct the vector-space splittings, prove
multilinearity, form the quotient of 3-cocycles by 2-coboundaries, and
prove equality there. D-valued cochains with a kernel predicate model
cochains valued in B = ker ∂. No completion or continuity condition is imposed.
-/
namespace HigherReconstruction.PeifferLinear

/-- The algebraic input after identifying the two-term model.
Exactness is stated at Λ, and the coefficient module B is ker bd.
The action axioms are over k; one may supply the three last fields by
the generator proofs above. -/
structure Extension (k A Λ D : Type*) [CommRing k] [Ring A] [Ring Λ]
    [AddCommGroup D] [Algebra k A] [Algebra k Λ] [Module k D] where
  bd : D →ₗ[k] Λ
  q : Λ →ₐ[k] A
  onto : Function.Surjective q
  exactAt : ∀ x, q x = 0 ↔ x ∈ LinearMap.range bd
  act : Actions Λ D
  leftOne : ∀ u, act.L 1 u = u
  rightOne : ∀ u, act.R 1 u = u
  L_smul : ∀ (r : k) x u, act.L x (r • u) = r • act.L x u
  R_smul : ∀ (r : k) x u, act.R x (r • u) = r • act.R x u
  smul_L : ∀ (r : k) x u, act.L (r • x) u = r • act.L x u
  smul_R : ∀ (r : k) x u, act.R (r • x) u = r • act.R x u
  left : ∀ x u, bd (act.L x u) = x * bd u
  right : ∀ x u, bd (act.R x u) = bd u * x
  peiffer : ∀ u w, act.L (bd u) w = act.R (bd w) u

namespace Extension

section Linear

variable {k A Λ D : Type*} [CommRing k] [Ring A] [Ring Λ]
  [AddCommGroup D] [Algebra k A] [Algebra k Λ] [Module k D]
  (X : Extension k A Λ D)

/-- A unital linear section and a normalized bilinear lift of its defect. -/
structure Choice where
  σ : A →ₗ[k] Λ
  lift : ∀ a, X.q (σ a) = a
  unital : σ 1 = 1
  v : A →ₗ[k] A →ₗ[k] D
  defect : ∀ a b, X.bd (v a b) = σ a * σ b - σ (a*b)
  normL : ∀ a, v 1 a = 0
  normR : ∀ a, v a 1 = 0

/-- Apply a linear lift to the multiplication defect. -/
def liftDefect (s : A →ₗ[k] Λ) (r : Λ →ₗ[k] D) : A →ₗ[k] A →ₗ[k] D :=
  LinearMap.mk₂ k (fun a b => r (s a * s b - s (a*b)))
    (by intro x y z; simp only [map_add, add_mul, map_sub]; abel)
    (by intro c x y; simp only [smul_mul_assoc, map_smul, map_sub, smul_sub])
    (by intro x y z; simp only [map_add, mul_add, map_sub]; abel)
    (by intro c x y; simp only [mul_smul_comm, map_smul, map_sub, smul_sub])

def mkChoice (s : A →ₗ[k] Λ) (hs : ∀ a, X.q (s a) = a) (h1 : s 1 = 1)
    (r : Λ →ₗ[k] D) (hr : ∀ x, X.q x = 0 → X.bd (r x) = x) : X.Choice where
  σ := s
  lift := hs
  unital := h1
  v := liftDefect s r
  defect a b := hr _ (by simp only [map_sub, map_mul, hs, sub_self])
  normL a := by simp [liftDefect, h1]
  normR a := by simp [liftDefect, h1]

end Linear

section Field

variable {k A Λ D : Type*} [Field k] [Ring A] [Ring Λ]
  [AddCommGroup D] [Algebra k A] [Algebra k Λ] [Module k D]
  (X : Extension k A Λ D)

/-- The lift r is defined on all of Λ, with the splitting required only
on im ∂. This avoids repeated subtype coercions in the defect formula. -/
theorem existsLift : ∃ r : Λ →ₗ[k] D, ∀ x, X.q x = 0 → X.bd (r x) = x := by
  obtain ⟨s, hs⟩ := X.bd.rangeRestrict.exists_rightInverse_of_surjective
    X.bd.range_rangeRestrict
  obtain ⟨r, hr⟩ := s.exists_extend
  refine ⟨r, ?_⟩
  intro x hx
  let u : LinearMap.range X.bd := ⟨x, (X.exactAt x).mp hx⟩
  have h₁ : r x = s u := LinearMap.congr_fun hr u
  have h₂ : X.bd (s u) = x := congrArg Subtype.val (LinearMap.congr_fun hs u)
  exact (congrArg X.bd h₁).trans h₂

/-- Adjust an ordinary linear section at 1 by a rank-one map into ker q. -/
theorem existsUnitalSection [Nontrivial A] :
    ∃ s : A →ₗ[k] Λ, (∀ a, X.q (s a) = a) ∧ s 1 = 1 := by
  obtain ⟨s, hs⟩ := X.q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr X.onto)
  have h : ∀ x, X.q (s x) = x := fun x => LinearMap.congr_fun hs x
  obtain ⟨f, _, hf⟩ :=
    (0 : (⊥ : Submodule k A) →ₗ[k] k).exists_extend_of_notMem
      (v := (1:A)) (by simp) (1:k)
  refine ⟨s + f.smulRight (1 - s 1), ?_, ?_⟩
  · intro x
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_smul,
      map_sub, map_one, h, sub_self, smul_zero, add_zero]
  · rw [LinearMap.add_apply, LinearMap.smulRight_apply, hf, one_smul]
    abel

theorem choices_exist [Nontrivial A] : Nonempty X.Choice := by
  obtain ⟨s, hs, h1⟩ := X.existsUnitalSection
  obtain ⟨r, hr⟩ := X.existsLift
  exact ⟨X.mkChoice s hs h1 r hr⟩

end Field

end Extension
end HigherReconstruction.PeifferLinear

namespace HigherReconstruction.PeifferLinear.Extension

section Cochains

variable {k A Λ D : Type*} [CommRing k] [Ring A] [Ring Λ]
  [AddCommGroup D] [Algebra k A] [Algebra k Λ] [Module k D]
  (X : Extension k A Λ D)

/-- Compare the actions attached to two sections on B. -/
theorem kernel_actions (s t : X.Choice) (x : A) (b : D) (hb : X.bd b = 0) :
    X.act.L (s.σ x) b = X.act.L (t.σ x) b ∧ X.act.R (s.σ x) b = X.act.R (t.σ x) b := by
  apply kernel_action_independent X.act X.bd.toAddMonoidHom X.peiffer _ hb
  exact (X.exactAt _).mp (by simp only [map_sub, s.lift, t.lift, sub_self])

/-- On B the section defines associative left and right A-actions. -/
theorem kernel_associative (s : X.Choice) (a b : A) (u : D) (hu : X.bd u = 0) :
    X.act.L (s.σ a) (X.act.L (s.σ b) u) = X.act.L (s.σ (a*b)) u ∧
    X.act.R (s.σ b) (X.act.R (s.σ a) u) = X.act.R (s.σ (a*b)) u := by
  rw [X.act.ll, X.act.rr]
  exact kernel_action_independent X.act X.bd.toAddMonoidHom X.peiffer _ hu _ _
    ⟨s.v a b, s.defect a b⟩

/-- This linear map is applied to *all* D-valued 2-cochains. It need
not square to zero there; only the B-valued submodule is a complex. -/
def bar2 (s : X.Choice) :
    (A →ₗ[k] A →ₗ[k] D) →ₗ[k] (A →ₗ[k] A →ₗ[k] A →ₗ[k] D) where
  toFun v := LinearMap.mk₂ k
    (fun a b =>
      { toFun := fun c => gamma X.act s.σ (fun x y => v x y) a b c
        map_add' := by
          intro c d
          simp only [gamma, mul_add, map_add, AddMonoidHom.add_apply]
          abel
        map_smul' := by
          intro r c
          simp only [gamma, mul_smul_comm, map_smul, X.L_smul, X.smul_R,
            RingHom.id_apply, smul_add, smul_sub] } : A → A → A →ₗ[k] D)
    (by
      intro a a' b
      apply LinearMap.ext
      intro c
      change gamma X.act s.σ (fun x y => v x y) (a+a') b c = gamma X.act s.σ (fun x y => v x y) a b c + gamma X.act s.σ (fun x y => v x y) a' b c
      simp only [gamma, add_mul, map_add, AddMonoidHom.add_apply, LinearMap.add_apply]
      abel)
    (by
      intro r a b
      apply LinearMap.ext
      intro c
      change gamma X.act s.σ (fun x y => v x y) (r • a) b c = r • gamma X.act s.σ (fun x y => v x y) a b c
      simp only [gamma, smul_mul_assoc, map_smul, X.smul_L, X.R_smul,
        LinearMap.smul_apply, smul_add, smul_sub])
    (by
      intro a b b'
      apply LinearMap.ext
      intro c
      change gamma X.act s.σ (fun x y => v x y) a (b+b') c = gamma X.act s.σ (fun x y => v x y) a b c + gamma X.act s.σ (fun x y => v x y) a b' c
      simp only [gamma, add_mul, mul_add, map_add, LinearMap.add_apply]
      abel)
    (by
      intro r a b
      apply LinearMap.ext
      intro c
      change gamma X.act s.σ (fun x y => v x y) a (r • b) c = r • gamma X.act s.σ (fun x y => v x y) a b c
      simp only [gamma, mul_smul_comm, smul_mul_assoc, map_smul, X.L_smul,
        X.R_smul, LinearMap.smul_apply, smul_add, smul_sub])
  map_add' v w := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro c
    change gamma X.act s.σ (fun x y => (v+w) x y) a b c =
      gamma X.act s.σ (fun x y => v x y) a b c + gamma X.act s.σ (fun x y => w x y) a b c
    simp only [gamma, map_add, LinearMap.add_apply]
    abel
  map_smul' r v := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro c
    change gamma X.act s.σ (fun x y => (r • v) x y) a b c =
      r • gamma X.act s.σ (fun x y => v x y) a b c
    simp only [gamma, LinearMap.smul_apply, X.L_smul, X.R_smul, smul_add, smul_sub]

theorem bar2_apply (s : X.Choice) (v : A →ₗ[k] A →ₗ[k] D) (a b c : A) :
    X.bar2 s v a b c = gamma X.act s.σ (fun x y => v x y) a b c := rfl

def cochains2 : Submodule k (A →ₗ[k] A →ₗ[k] D) where
  carrier := {v | ∀ x y, X.bd (v x y) = 0}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro f g hf hg x y
    simp only [LinearMap.add_apply, map_add, hf x y, hg x y, add_zero]
  smul_mem' := by
    intro r f hf x y
    simp only [LinearMap.smul_apply, map_smul, hf x y, smul_zero]

def cycles3 (s : X.Choice) : Submodule k (A →ₗ[k] A →ₗ[k] A →ₗ[k] D) where
  carrier := {g | (∀ x y z, X.bd (g x y z) = 0) ∧
    ∀ x y z w, delta3 X.act s.σ (fun a b c => g a b c) x y z w = 0}
  zero_mem' := by
    constructor
    · intro a b c; simp
    · intro a b c d; simp [delta3]
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    constructor
    · intro a b c
      simp only [LinearMap.add_apply, map_add, hf, hg, add_zero]
    · intro a b c d
      have sum := congrArg₂ (· + ·) (hf' a b c d) (hg' a b c d)
      simp only [add_zero] at sum
      refine Eq.trans ?_ sum
      simp only [delta3, LinearMap.add_apply, map_add]
      abel
  smul_mem' := by
    rintro r f ⟨hf, hf'⟩
    constructor
    · intro a b c
      simp only [LinearMap.smul_apply, map_smul, hf, smul_zero]
    · intro a b c d
      have scale := congrArg (r • ·) (hf' a b c d)
      simp only [smul_zero] at scale
      refine Eq.trans ?_ scale
      simp only [delta3, LinearMap.smul_apply, X.L_smul, X.R_smul, smul_add, smul_sub]

end Cochains
end HigherReconstruction.PeifferLinear.Extension

namespace HigherReconstruction.PeifferLinear.Extension

section BarQuotient

variable {k A Λ D : Type*} [CommRing k] [Ring A] [Ring Λ]
  [AddCommGroup D] [Algebra k A] [Algebra k Λ] [Module k D]
  (X : Extension k A Λ D)

/-- Supply the standard subtype instance explicitly: unification of the
nested LinearMap additive structures would otherwise stall. -/
instance cycles3Add (s : X.Choice) : AddCommGroup (X.cycles3 s) :=
  @Submodule.addCommGroup k (A →ₗ[k] A →ₗ[k] A →ₗ[k] D) _ _ _ (X.cycles3 s)

/-- The square vanishes on B-valued cochains by Peiffer, not by
silently treating σ as an algebra homomorphism. -/
theorem bar2_into_cycles (s : X.Choice) (w : X.cochains2) :
    X.bar2 s w.val ∈ X.cycles3 s := by
  have hw : ∀ x y, X.bd (w.val x y) = 0 := w.property
  constructor
  · intro a b c
    simp only [bar2_apply, gamma, map_add, map_sub, X.left, X.right, hw,
      mul_zero, zero_mul, sub_zero, add_zero]
  · intro a b c d
    change delta3 X.act s.σ (gamma X.act s.σ (fun x y => w.val x y)) a b c d = 0
    have hL := (peiffer_annihilates_kernel X.act X.bd.toAddMonoidHom X.peiffer
      (s.v a b) _ (hw c d)).1
    have hR := (peiffer_annihilates_kernel X.act X.bd.toAddMonoidHom X.peiffer
      (s.v c d) _ (hw a b)).2
    simp only [LinearMap.toAddMonoidHom_coe] at hL hR
    rw [delta_gamma_remainder, ← s.defect a b, ← s.defect c d, hL, hR, sub_zero]

def differential2 (s : X.Choice) : X.cochains2 →ₗ[k] X.cycles3 s :=
  ((X.bar2 s).comp X.cochains2.subtype).codRestrict (X.cycles3 s) (X.bar2_into_cycles s)

/-- The degree-three algebraic Hochschild group by the explicit bar formula.
No comparison with a separate Ext implementation is assumed here. -/
abbrev HH3 (s : X.Choice) := (X.cycles3 s) ⧸ LinearMap.range (X.differential2 s)

/-- The first choice fixes the presentation of the coefficient actions;
the second computes the representative. They need not coincide. -/
def representative (s t : X.Choice) : X.cycles3 s := by
  have h : ∀ x y z, X.bd (X.bar2 t t.v x y z) = 0 :=
    boundary_gamma X.act X.bd.toAddMonoidHom t.σ (fun a b => t.v a b)
      X.left X.right t.defect
  refine ⟨X.bar2 t t.v, h, ?_⟩
  intro a b c d
  unfold delta3
  rw [(X.kernel_actions s t a _ (h b c d)).1, (X.kernel_actions s t d _ (h a b c)).2]
  exact cocycle_gamma X.act X.bd.toAddMonoidHom t.σ (fun x y => t.v x y)
    t.defect X.peiffer a b c d

/-- Unit-normalization in each of the three arguments. -/
theorem normalized (s t : X.Choice) (a b : A) :
    (X.representative s t).val 1 a b = 0 ∧ (X.representative s t).val a 1 b = 0 ∧
      (X.representative s t).val a b 1 = 0 := by
  change X.bar2 t t.v 1 a b = 0 ∧ X.bar2 t t.v a 1 b = 0 ∧ X.bar2 t t.v a b 1 = 0
  simp only [bar2_apply, gamma, t.unital, t.normL, t.normR, X.leftOne, X.rightOne,
    one_mul, mul_one, map_zero, sub_self, add_zero, zero_sub, neg_add_cancel,
    zero_add, and_self]

def cls (s t : X.Choice) : X.HH3 s := Submodule.Quotient.mk (X.representative s t)

/-- A bilinear correction, prior to restricting its difference to B. -/
def linearCorrection (t u : X.Choice) (r : A →ₗ[k] D) : A →ₗ[k] A →ₗ[k] D :=
  LinearMap.mk₂ k (correction X.act t.σ u.σ r)
    (by intro a b c; simp only [correction, map_add, add_mul, AddMonoidHom.add_apply]; abel)
    (by intro p a b; simp only [correction, smul_mul_assoc, map_smul, X.smul_L,
          X.R_smul, smul_add, smul_sub])
    (by intro a b c; simp only [correction, map_add, mul_add, AddMonoidHom.add_apply]; abel)
    (by intro p a b; simp only [correction, mul_smul_comm, map_smul, X.smul_R,
          X.L_smul, smul_add, smul_sub])

theorem cls_eq_of_lift (s t u : X.Choice) (r : A →ₗ[k] D)
    (hr : ∀ a, X.bd (r a) = t.σ a - u.σ a) : X.cls s t = X.cls s u := by
  let w := t.v - (u.v + X.linearCorrection t u r)
  have hw := change_defect_lift X.act X.bd.toAddMonoidHom t.σ
    (correctedLift X.act t.σ u.σ r (fun a b => u.v a b)) (fun a b => t.v a b)
    (corrected_defect X.act X.bd.toAddMonoidHom t.σ u.σ r
      (fun a b => u.v a b) X.left X.right u.defect hr) t.defect
  have hker : ∀ x y, X.bd (w x y) = 0 := hw.1
  unfold cls
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨⟨w, hker⟩, ?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  apply LinearMap.ext
  intro c
  change gamma X.act s.σ (fun x y => w x y) a b c =
    gamma X.act t.σ (fun x y => t.v x y) a b c - gamma X.act u.σ (fun x y => u.v x y) a b c
  have hs : gamma X.act s.σ (fun x y => w x y) a b c =
      gamma X.act t.σ (fun x y => w x y) a b c := by
    unfold gamma
    rw [(X.kernel_actions s t a _ (hker b c)).1, (X.kernel_actions s t c _ (hker a b)).2]
  rw [hs, ← gamma_corrected X.act X.bd.toAddMonoidHom t.σ u.σ r
    (fun a b => u.v a b) X.left X.right u.defect hr X.peiffer]
  exact (hw.2 a b c).symm

end BarQuotient

/-- Independence in the actual bar quotient, with the linear change lift
constructed using vector-space splitting, rather than postulated. -/
theorem cls_independent {k A Λ D : Type*} [Field k] [Ring A] [Ring Λ]
    [AddCommGroup D] [Algebra k A] [Algebra k Λ] [Module k D]
    (X : Extension k A Λ D) (s t u : X.Choice) : X.cls s t = X.cls s u := by
  obtain ⟨r, hr⟩ := X.existsLift
  apply X.cls_eq_of_lift s t u (r.comp (t.σ - u.σ))
  intro a
  exact hr (t.σ a - u.σ a) (by simp only [map_sub, t.lift, u.lift, sub_self])

end HigherReconstruction.PeifferLinear.Extension

/-! ## The controls in the linear bar quotient itself -/
namespace HigherReconstruction.PeifferTest

open PeifferLinear
variable {k : Type*} [CommRing k]

instance dualAlgebra : Algebra k (Dual k) where
  smul r x := dual (r*x.1) (r*x.2)
  algebraMap :=
    { toFun := fun r => dual r 0
      map_zero' := rfl
      map_one' := rfl
      map_add' := by intro x y; simp
      map_mul' := by intro x y; simp }
  commutes' r x := mul_comm _ _
  smul_def' r x := by
    change dual (r*x.1) (r*x.2) = dual r 0 * dual x.1 x.2
    simp

instance cubicAlgebra : Algebra k (Cubic k) where
  smul r x := cubic (r*x.1) (r*x.2.1) (r*x.2.2)
  algebraMap :=
    { toFun := fun r => cubic r 0 0
      map_zero' := rfl
      map_one' := rfl
      map_add' := by intro x y; simp
      map_mul' := by intro x y; simp }
  commutes' r x := mul_comm _ _
  smul_def' r x := by
    change cubic (r*x.1) (r*x.2.1) (r*x.2.2) = cubic r 0 0 * cubic x.1 x.2.1 x.2.2
    simp

def bdLinear : (k × k) →ₗ[k] Cubic k where
  toFun := bd
  map_add' := map_add bd
  map_smul' r u := by
    change cubic 0 0 (r*u.1) = cubic (r*0) (r*0) (r*u.1)
    simp

def qAlg : Cubic k →ₐ[k] Dual k where
  toFun := quotient₀
  map_one' := rfl
  map_zero' := rfl
  map_mul' := quotient_mul
  map_add' := quotient_add
  commutes' _ := rfl

theorem op_smul (r b : k) (x : Cubic k) (u : k × k) :
    op b x (r • u) = r • op b x u := by
  change (x.1*(r*u.1), x.1*(r*u.2)+b*x.2.1*(r*u.1)) =
    (r*(x.1*u.1), r*(x.1*u.2+b*x.2.1*u.1))
  simp only [Prod.mk.injEq]
  constructor <;> ring

theorem smul_op (r b : k) (x : Cubic k) (u : k × k) :
    op b (r • x) u = r • op b x u := by
  change (r*x.1*u.1, r*x.1*u.2+b*(r*x.2.1)*u.1) =
    (r*(x.1*u.1), r*(x.1*u.2+b*x.2.1*u.1))
  simp only [Prod.mk.injEq]
  constructor <;> ring

def model (b : k) : Extension k (Dual k) (Cubic k) (k × k) where
  bd := bdLinear
  q := qAlg
  onto x := ⟨section₀ x, quotient_section x⟩
  exactAt x := quotient_kernel x
  act := actions b
  leftOne := op_unit b
  rightOne := op_unit 0
  L_smul r := op_smul r b
  R_smul r := op_smul r 0
  smul_L r := smul_op r b
  smul_R r := smul_op r 0
  left := op_equivariant b
  right x u := (op_equivariant 0 x u).trans (mul_comm x (bd u))
  peiffer := peiffer b

def sLinear : Dual k →ₗ[k] Cubic k where
  toFun := section₀
  map_add' := map_add section₀
  map_smul' r x := by
    change cubic (r*x.1) (r*x.2) 0 = cubic (r*x.1) (r*x.2) (r*0)
    simp

def vLinear : Dual k →ₗ[k] Dual k →ₗ[k] (k × k) :=
  LinearMap.mk₂ k defectLift
    (by
      intro x y z
      change ((x.2+y.2)*z.2,(0:k)) = (x.2*z.2+y.2*z.2,0+0)
      simp [add_mul])
    (by
      intro r x y
      change (r*x.2*y.2,(0:k)) = (r*(x.2*y.2),r*0)
      simp [mul_assoc])
    (by
      intro x y z
      change (x.2*(y.2+z.2),(0:k)) = (x.2*y.2+x.2*z.2,0+0)
      simp [mul_add])
    (by
      intro r x y
      change (x.2*(r*y.2),(0:k)) = (r*(x.2*y.2),r*0)
      simp [mul_left_comm])

def choice (b : k) : (model b).Choice where
  σ := sLinear
  lift := quotient_section
  unital := rfl
  v := vLinear
  defect := defect
  normL a := by change ((0:k)*a.2, (0:k)) = (0,0); simp
  normR a := by change (a.2*(0:k), (0:k)) = (0,0); simp

/-- The zero control represents the zero coset. -/
theorem zero_class :
    (model (0:k)).cls (choice 0) (choice 0) = 0 := by
  have h : (model (0:k)).representative (choice 0) (choice 0) = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro z
    exact zero_control x y z
  unfold Extension.cls
  rw [h]
  exact map_zero (LinearMap.range ((model (0:k)).differential2 (choice 0))).mkQ

/-- In the other control the class, and not just the trilinear map,
is nonzero in the quotient by all bilinear coboundaries. -/
theorem nonzero_class [Nontrivial k] :
    (model (1:k)).cls (choice 1) (choice 1) ≠ 0 := by
  intro h
  let X := model (1:k)
  let s : X.Choice := choice 1
  have hq : (Submodule.Quotient.mk (X.representative s s) : X.HH3 s) =
      Submodule.Quotient.mk (0 : X.cycles3 s) := by
    exact h.trans (map_zero (LinearMap.range (X.differential2 s)).mkQ).symm
  have hr := (Submodule.Quotient.eq _).mp hq
  rw [sub_zero] at hr
  obtain ⟨w, hw⟩ := hr
  apply test_not_coboundary (k := k)
  refine ⟨fun x y => w.val x y, w.property, ?_, ?_, ?_⟩
  · intro y; simp only [map_zero, LinearMap.zero_apply]
  · intro x; exact map_zero (w.val x)
  · intro x y z
    exact congrArg (fun u : X.cycles3 s => u.val x y z) hw.symm

end HigherReconstruction.PeifferTest

#print axioms HigherReconstruction.boundary_gamma
#print axioms HigherReconstruction.cocycle_gamma
#print axioms HigherReconstruction.kernel_action_independent
#print axioms HigherReconstruction.gamma_independence
#print axioms HigherReconstruction.BalancedModel.representative
#print axioms HigherReconstruction.PeifferTest.test_cycle
#print axioms HigherReconstruction.PeifferTest.test_cocycle
#print axioms HigherReconstruction.PeifferTest.zero_control
#print axioms HigherReconstruction.PeifferTest.test_not_coboundary
#print axioms HigherReconstruction.PeifferLinear.Extension.choices_exist
#print axioms HigherReconstruction.PeifferLinear.Extension.bar2_into_cycles
#print axioms HigherReconstruction.PeifferLinear.Extension.normalized
#print axioms HigherReconstruction.PeifferLinear.Extension.cls_independent
#print axioms HigherReconstruction.PeifferTest.zero_class
#print axioms HigherReconstruction.PeifferTest.nonzero_class
