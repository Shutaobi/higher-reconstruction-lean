import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Multilinear.Basis
import HigherReconstruction.HHAngularAxisCocycle
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! Finite polynomial laws in the integral exponents. Values are in
the actual Laurent exterior algebra, not at an evaluation u=1. -/
namespace Laurent
open MvPolynomial
variable {J : Type}

def atZ (z : J → ℤ) (p : MvPolynomial J k) := eval (fun i => (z i : k)) p

theorem nat_grid {p : MvPolynomial J k}
    (h : ∀ z : J → ℕ, atZ (fun i => (z i:ℤ)) p = 0) : p = 0 := by
  apply MvPolynomial.funext_set (fun _ => Set.range (fun n : ℕ => (n:k)))
    (fun _ => Set.infinite_range_of_injective (show Function.Injective (fun n : ℕ => (n:k)) from Nat.cast_injective))
  intro x hx
  choose z hz using fun i => hx i (Set.mem_univ i)
  have e (i : J) : ((z i:ℤ):k) = x i := by rw [Int.cast_natCast]; exact hz i
  simpa only [atZ,e,map_zero] using h z

/-- A finite sum of real operator outputs with polynomial scalar coefficients.
Each coefficient vector itself may contain any finite Laurent support. -/
inductive Law : ((J → ℤ) → Exterior k I) → Prop
  | pure (p : MvPolynomial J k) (x : Exterior k I) : Law (fun z => atZ z p • x)
  | plus {f g : (J → ℤ) → Exterior k I} (a : Law f) (b : Law g) : Law (fun z => f z + g z)

namespace Law
variable {f g : (J → ℤ) → Exterior k I}

theorem constant (x : Exterior k I) : Law (fun _ : J → ℤ => x) := by
  simpa only [atZ,map_one,one_smul] using Law.pure (1 : MvPolynomial J k) x

theorem post (h : Law f) (L : Module.End k (Exterior k I)) :
    Law (fun z => L (f z)) := by
  induction h with
  | pure p x =>
    simp only [map_smul]
    exact Law.pure p (L x)
  | plus a b i j =>
    simp only [map_add]
    exact i.plus j

theorem scale (h : Law f) (p : MvPolynomial J k) :
    Law (fun z => atZ z p • f z) := by
  induction h with
  | pure q x =>
    simpa only [atZ,map_mul,smul_smul] using Law.pure (p*q) x
  | plus a b i j =>
    simp only [smul_add]
    exact i.plus j

theorem times (a : Law f) (b : Law g) : Law (fun z => f z * g z) := by
  induction a with
  | pure p x =>
    simp only [smul_mul_assoc]
    exact (b.post (LinearMap.mulLeft k x)).scale p
  | plus x y i j =>
    simp only [add_mul]
    exact i.plus j

theorem coordinate (h : Law f) (L : Exterior k I →ₗ[k] k) :
    ∃ p : MvPolynomial J k, ∀ z, L (f z) = atZ z p := by
  induction h with
  | pure p x =>
    refine ⟨p*C (L x),?_⟩
    intro z
    rw [map_smul,smul_eq_mul,atZ,atZ,map_mul,eval_C]
  | plus a b i j =>
    obtain ⟨p,x⟩ := i
    obtain ⟨q,y⟩ := j
    refine ⟨p+q,?_⟩
    intro z
    rw [map_add,x,y,atZ,atZ,atZ,map_add]

theorem identically (a : Law f) (P : Palette k I)
    (h : ∀ z : J → ℕ, f (fun i => (z i:ℤ)) = 0) (z : J → ℤ) :
    f z = 0 := by
  apply P.basic.repr.injective
  apply Finsupp.ext
  intro y
  obtain ⟨p,e⟩ := a.coordinate (P.basic.coord y)
  have u : p = 0 := nat_grid (fun w => by rw [← e,h,map_zero])
  change P.basic.coord y (f z) = P.basic.coord y 0
  rw [e,u,atZ,map_zero,map_zero]

end Law

#print axioms nat_grid
#print axioms Law.times
#print axioms Law.identically
end Laurent
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! Operators ∂_u and all falling factorials on actual Laurent powers.
Allow an arbitrary homogeneous coefficient monomial at any vertex, not
just a ground input, with an additional integer offset. -/
namespace Laurent
open MvPolynomial
variable {J : Type}
variable (P : Palette k I)

def du : Module.End k (Exterior k I) :=
  (HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.scale k I (-1)).comp (euler P)

theorem du_apply (x : Exterior k I) : du P x = period k (-1) • euler P x := rfl

theorem du_normal (x : Exterior k I) : du P x = naked P none (norm x) := rfl

theorem du_shift (z : ℤ) (x : Exterior k I) :
    du P (period k z • x) =
      period k z • du P x + (z:k) • period k (z-1) • x := by
  rw [du_apply,euler_period,smul_add,smul_comm (period k (-1)) (period k z),
    smul_comm (period k (-1)) (z:k),← mul_smul (period k (-1)) (period k z) x,periods,
    show -1+z = z-1 by omega,du_apply]

theorem du_pure (j : ℤ) (x : P.S) :
    du P (period k j • x.val) =
      (j:k) • period k (j-1) • x.val := by
  simpa only [du_normal,P.basic_eq] using logarithmic P (x,j)

def falling (p : MvPolynomial J k) (r : ℕ) : MvPolynomial J k :=
  ∏ t ∈ Finset.range r, (p-C (t:k))

theorem falling_eval (p : MvPolynomial J k) (z : J → ℤ) (j : ℤ) (eq : atZ z p = (j:k)) (r : ℕ) :
    atZ z (falling p r) = ∏ t ∈ Finset.range r, (((j-t:ℤ)):k) := by
  simp only [atZ] at eq
  simp only [atZ,falling,map_prod,map_sub,eval_C,eq,Int.cast_sub,Int.cast_natCast]

theorem repeated_u (p : MvPolynomial J k) (z : J → ℤ) (j : ℤ) (eq : atZ z p = (j:k))
    (r : ℕ) (x : P.S) :
    (du P ^ r) (period k j • x.val) =
      atZ z (falling p r) • period k (j-r) • x.val := by
  induction r with
  | zero =>
    rw [pow_zero,Module.End.one_apply,falling,Finset.range_zero,Finset.prod_empty,
      atZ,map_one,one_smul,Nat.cast_zero,sub_zero]
  | succ r ih =>
    rw [pow_succ',Module.End.mul_apply,ih,map_smul,du_pure,
      falling_eval p z j eq r,falling_eval p z j eq (r+1),
      Finset.prod_range_succ,smul_smul,Nat.cast_succ,
      show j - r - 1 = j - ((r:ℤ) + 1) by omega]

theorem at_vertex (i : J) (z : J → ℤ) (j : ℤ) (r : ℕ) (x : P.S) :
    (du P ^ r) (period k (z i + j) • x.val) =
      atZ z (falling (X i + C (j:k)) r) • period k (z i+j-r) • x.val :=
  repeated_u P _ z _ (by simp [atZ]) _ _

#print axioms du_normal
#print axioms du_shift
#print axioms repeated_u
#print axioms at_vertex
end Laurent
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! A fixed coefficient or output shift is part of the vector-valued
polynomial, so no cancellation between different shifts is assumed. -/
namespace Laurent
open MvPolynomial
variable {J : Type} [DecidableEq J]

def degreeSum (s : Finset J) (z : J → ℤ) := ∑ i ∈ s, z i
def exponent (k : Type) [Field k] (s : Finset J) : MvPolynomial J k :=
  ∑ j ∈ s, X j

theorem eval_exponent (s : Finset J) (z : J → ℤ) :
    atZ z (exponent k s) = (degreeSum s z:k) := by
  simp [degreeSum,exponent,atZ]

/-- The degree of the common period factor is the sum of all incoming
Laurent exponents. The remaining finite expression has polynomial
dependence on those exponents. -/
def Row (s : Finset J) (f : (J → ℤ) → Exterior k I) : Prop :=
  ∃ g : (J → ℤ) → Exterior k I, Law g ∧ ∀ z, f z = period k (degreeSum s z) • g z

namespace Row
variable {s t : Finset J} {f g : (J → ℤ) → Exterior k I}

theorem const (x : Exterior k I) : Row (∅:Finset J) (fun _ => x) := by
  refine ⟨_,Law.constant x,?_⟩
  intro z
  rw [degreeSum,Finset.sum_empty,show period k 0 = 1 from rfl,one_smul]

theorem input (j : J) (x : Exterior k I) : Row {j} (fun z => period k (z j) • x) := by
  refine ⟨_,Law.constant x,?_⟩
  intro z
  rw [degreeSum,Finset.sum_singleton]

theorem empty (s : Finset J) : Row s (fun _ => (0 : Exterior k I)) :=
  ⟨_,Law.constant 0,fun _ => (smul_zero _).symm⟩

theorem add (a : Row s f) (b : Row s g) : Row s (fun z => f z + g z) := by
  obtain ⟨u,a,r⟩ := a
  obtain ⟨v,b,q⟩ := b
  exact ⟨_,a.plus b,fun z => by dsimp only; rw [r,q,smul_add]⟩

theorem scale (a : Row s f) (r : k) : Row s (fun z => r • f z) := by
  obtain ⟨u,a,h⟩ := a
  refine ⟨_,a.scale (C r),?_⟩
  intro z
  dsimp only
  rw [h,smul_comm,atZ,eval_C]

theorem sub (a : Row s f) (b : Row s g) : Row s (fun z => f z - g z) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using a.add (b.scale (-1))

theorem product (a : Row s f) (b : Row t g) (h : Disjoint s t) :
    Row (s ∪ t) (fun z => f z * g z) := by
  obtain ⟨u,a,r⟩ := a
  obtain ⟨v,b,q⟩ := b
  refine ⟨_,a.times b,?_⟩
  intro z
  dsimp only
  rw [r,q,smul_mul_assoc,mul_smul_comm,← mul_smul,periods,
    degreeSum,degreeSum,degreeSum,Finset.sum_union h]

theorem exteriorHit (a : Row s f) (i : I) : Row s (fun z => D k i (f z)) := by
  obtain ⟨u,a,h⟩ := a
  refine ⟨_,a.post (D k i),?_⟩
  intro z
  dsimp only
  rw [h]
  exact map_smul (Graph.diff k i) _ _

theorem eulerHit (a : Row s f) (P : Palette k I) : Row s (fun z => euler P (f z)) := by
  obtain ⟨u,a,h⟩ := a
  refine ⟨_,(a.post (euler P)).plus (a.scale (exponent k s)),?_⟩
  intro z
  dsimp only
  rw [h,euler_period,smul_add,eval_exponent,smul_comm ((degreeSum s z):k)]

theorem periodHit (a : Row s f) (P : Palette k I) : Row s (fun z => du P (f z)) := by
  obtain ⟨u,b,h⟩ := a.eulerHit P
  refine ⟨_,b.post (HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.scale k I (-1)),?_⟩
  intro z
  dsimp only
  dsimp only at h
  rw [du_apply,h,smul_comm (period k (-1))]
  rfl

theorem periodHits (a : Row s f) (P : Palette k I) (r : ℕ) :
    Row s (fun z => (du P ^ r) (f z)) := by
  induction r with
  | zero => simpa only [pow_zero,Module.End.one_apply] using a
  | succ r ih =>
    simp only [pow_succ',Module.End.mul_apply]
    exact ih.periodHit P

theorem all_powers (a : Row s f) (P : Palette k I)
    (h : ∀ z : J → ℕ, f (fun i => (z i:ℤ)) = 0) (z : J → ℤ) :
    f z = 0 := by
  obtain ⟨u,a,r⟩ := a
  have b (w : J → ℕ) : u (fun i => (w i:ℤ)) = 0 := by
    let v := fun i => (w i:ℤ)
    change u v = 0
    rw [← undo (degreeSum s v) (u v),← r,h,smul_zero]
  rw [r,a.identically P b,smul_zero]

theorem extend (a : Row s f) (b : Row s g) (P : Palette k I)
    (h : ∀ z : J → ℕ, f (fun i => (z i:ℤ)) = g (fun i => (z i:ℤ))) (z : J → ℤ) :
    f z = g z :=
  sub_eq_zero.mp ((a.sub b).all_powers P (fun v => sub_eq_zero.mpr (h v)) z)

end Row
#print axioms Row.product
#print axioms Row.periodHits
#print axioms Row.all_powers
#print axioms Row.extend
end Laurent
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! Fixed expressions for mixed graphs. The slots J include *both*
aerial coefficient inputs and ordinary arguments. Each appears once:
products have disjoint supports. A derivative may hit an entire nested
expression, so compositions on the two sides need not have the same
shape or the same allocation of period hits. -/
namespace Laurent
variable {J : Type} [DecidableEq J]

inductive Hit (k I : Type)
  | theta (i : I)
  | partialU (r : ℕ)
  | logU
  | weight (c : k)

variable (P : Palette k I)

def Hit.act : Hit k I → Module.End k (Exterior k I)
  | .theta i => D k i
  | .partialU r => du P ^ r
  | .logU => euler P
  | .weight c => c • LinearMap.id

theorem Row.act {s : Finset J} {f : (J → ℤ) → Exterior k I}
    (a : Row s f) (o : Hit k I) :
    Row s (fun z => o.act P (f z)) := by
  cases o with
  | theta i => exact a.exteriorHit i
  | partialU r => exact a.periodHits P r
  | logU => exact a.eulerHit P
  | weight c => exact a.scale c

abbrev Inputs (J k I : Type) [Field k] [DecidableEq I] := J → Exterior k I

inductive Expr : Finset J → (Inputs J k I → Exterior k I) → Prop
  | coeff (x : Exterior k I) : Expr ∅ (fun _ => x)
  | nil (s : Finset J) : Expr s (fun _ => 0)
  | vertex (j : J) : Expr {j} (fun v => v j)
  | sum {s : Finset J} {f g : Inputs J k I → Exterior k I}
      (a : Expr s f) (b : Expr s g) : Expr s (fun v => f v + g v)
  | product {s t : Finset J} {f g : Inputs J k I → Exterior k I}
      (e : Disjoint s t) (a : Expr s f) (b : Expr t g) :
      Expr (s ∪ t) (fun v => f v * g v)
  | applyHit {s : Finset J} {f : Inputs J k I → Exterior k I}
      (a : Expr s f) (o : Hit k I) : Expr s (fun v => o.act P (f v))

namespace Expr
variable {P} {s t : Finset J} {f g : Inputs J k I → Exterior k I}

theorem shift (a : Expr P s f) (v : Inputs J k I) :
    Row s (fun z => f (fun j => period k (z j) • v j)) := by
  induction a with
  | coeff x => exact Row.const x
  | nil s => exact Row.empty s
  | vertex j => exact Row.input j (v j)
  | sum a b i j => exact i.add j
  | product e a b i j => exact i.product j e
  | applyHit a o i => exact Row.act P i o

theorem outside (a : Expr P s f) (v : Inputs J k I) {j : J}
    (h : j ∉ s) (x : Exterior k I) : f (Function.update v j x) = f v := by
  induction a with
  | coeff | nil => rfl
  | vertex l =>
    simp only [Finset.mem_singleton] at h
    exact Function.update_of_ne (Ne.symm h) _ _
  | sum a b i q => dsimp only; rw [i h,q h]
  | product e a b i q =>
    simp only [Finset.mem_union,not_or] at h
    dsimp only
    rw [i h.1,q h.2]
  | applyHit a o i => dsimp only; rw [i h]

theorem slot (a : Expr P s f) (v : Inputs J k I) {j : J}
    (h : j ∈ s) :
    ∃ L : Module.End k (Exterior k I), ∀ x, f (Function.update v j x) = L x := by
  induction a with
  | coeff => simp at h
  | nil => exact ⟨0,fun _ => rfl⟩
  | vertex l =>
    simp only [Finset.mem_singleton] at h
    subst l
    exact ⟨LinearMap.id,fun x => Function.update_self _ _ _⟩
  | sum a b i q =>
    obtain ⟨u,h₁⟩ := i h
    obtain ⟨w,h₂⟩ := q h
    exact ⟨u+w,fun x => by dsimp only; rw [h₁,h₂];rfl⟩
  | @product l r b c e a d i q =>
    rcases Finset.mem_union.mp h with hj | hj
    · obtain ⟨u,h₁⟩ := i hj
      have h₂ : j ∉ r := Finset.disjoint_left.mp e hj
      exact ⟨(LinearMap.mulRight k (c v)).comp u,
        fun x => by dsimp only; rw [h₁,d.outside v h₂];rfl⟩
    · obtain ⟨u,h₁⟩ := q hj
      have h₂ : j ∉ l := Finset.disjoint_right.mp e hj
      exact ⟨(LinearMap.mulLeft k (b v)).comp u,
        fun x => by dsimp only; rw [h₁,a.outside v h₂];rfl⟩
  | applyHit a o i =>
    obtain ⟨u,h₁⟩ := i h
    exact ⟨(o.act P).comp u,fun x => by dsimp only; rw [h₁];rfl⟩

variable [Fintype J]

def multilinear (a : Expr P Finset.univ f) :
    MultilinearMap k (fun _ : J => Exterior k I) (Exterior k I) :=
  MultilinearMap.mk' f (by
    intro v j x y
    obtain ⟨u,h⟩ := a.slot v (Finset.mem_univ j)
    rw [h,h,h,map_add]) (by
    intro v j t x
    obtain ⟨u,h⟩ := a.slot v (Finset.mem_univ j)
    rw [h,h,map_smul])

theorem polynomial_to_laurent (a : Expr P Finset.univ f) (b : Expr P Finset.univ g)
    (polynomial : ∀ (v : J → P.S) (z : J → ℕ),
      f (fun i => P.basic (v i,z i)) = g (fun i => P.basic (v i,z i))) : f = g := by
  have m : a.multilinear = b.multilinear := by
    refine Module.Basis.ext_multilinear (fun _ => P.basic) (fun w => ?_)
    let v : J → P.S := fun i => (w i).1
    let x : Inputs J k I := fun i => (v i).val
    have e := (a.shift x).extend (b.shift x) P (by
      intro z
      simpa only [P.basic_eq,x] using polynomial v z) (fun i => (w i).2)
    change f (fun i => P.basic (w i)) = g (fun i => P.basic (w i))
    simpa only [P.basic_eq,x,v] using e
  funext v
  exact DFunLike.congr_fun m v

end Expr
#print axioms Expr.shift
#print axioms Expr.slot
#print axioms Expr.polynomial_to_laurent
end Laurent
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! A fixed arity, fixed number of aerial vertices, fixed order of
incoming flags. All signs and weights may depend on the exterior labels;
the period exponent is *not* one of those labels. The identity itself
is the named external polynomial-coordinate input. -/
namespace Laurent
variable {J : Type} [DecidableEq J]
variable (P : Palette k I)
open scoped Classical

def incoming (x : Exterior k I) (hs : List (Hit k I)) : Exterior k I :=
  hs.foldl (fun y h => h.act P y) x

theorem Expr.incoming {s : Finset J} {x : Inputs J k I → Exterior k I}
    (a : Expr P s x) (hs : List (Hit k I)) :
    Expr P s (fun v => Laurent.incoming P (x v) hs) := by
  induction hs generalizing s x with
  | nil => exact a
  | cons o hs ih => exact ih (a.applyHit o)

def wedge (r : J → List (Hit k I)) (order : List J) (v : Inputs J k I) :=
  (order.map (fun j => incoming P (v j) (r j))).prod

theorem wedge_expr (r : J → List (Hit k I)) (order : List J) (h : order.Nodup) :
    Expr P order.toFinset (wedge P r order) := by
  induction order with
  | nil =>
    rw [List.toFinset_nil]
    exact Expr.coeff 1
  | cons j order ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,← Finset.singleton_union]
    exact Expr.product (by simp [a]) ((Expr.vertex j).incoming P (r j)) (ih b)

variable [Fintype J]

structure Packet (P : Palette k I) (J : Type) [Fintype J] [DecidableEq J] where
  flags : J → List (Hit k I)
  order : List J
  unique : order.Nodup
  complete : order.toFinset = Finset.univ
  signWeight : (J → P.S) → k

def Packet.apply (a : Packet P J) (v : J → P.S) (x : Inputs J k I) :=
  a.signWeight v • wedge P a.flags a.order x

theorem Packet.express (a : Packet P J) (v : J → P.S) :
    Expr P Finset.univ (a.apply P v) := by
  have h := wedge_expr P a.flags a.order a.unique
  rw [a.complete] at h
  exact h.applyHit (.weight (a.signWeight v))

def combine (r : List (Packet P J)) (v : J → P.S) (x : Inputs J k I) :=
  (r.map (fun a => a.apply P v x)).sum

theorem combine_expr (r : List (Packet P J)) (v : J → P.S) :
    Expr P Finset.univ (combine P r v) := by
  induction r with
  | nil => exact Expr.nil Finset.univ
  | cons a r ih => exact (a.express P v).sum ih

theorem sector {f g : (J → P.S) → Inputs J k I → Exterior k I}
    (a : ∀ v, Expr P Finset.univ (f v)) (b : ∀ v, Expr P Finset.univ (g v))
    (polynomial : ∀ (v : J → P.S) (z : J → ℕ),
      f v (fun i => P.basic (v i,z i)) = g v (fun i => P.basic (v i,z i)))
    (w : J → P.S × ℤ) :
    f (Prod.fst ∘ w) (P.basic ∘ w) = g (Prod.fst ∘ w) (P.basic ∘ w) := by
  let v := Prod.fst ∘ w
  let x : Inputs J k I := fun i => (v i).val
  have e := ((a v).shift x).extend ((b v).shift x) P (by
    intro z
    simpa only [P.basic_eq,x] using polynomial v z) (Prod.snd ∘ w)
  simpa only [Function.comp_def,P.basic_eq,x,v] using e

/-- The aerial coefficient slots are not frozen: each receives its own
independent non-negative test exponent and hence an arbitrary Laurent power. -/
theorem graph_extension {b m : ℕ}
    (l r : List (Packet P (Fin b ⊕ Fin m)))
    (polynomial : ∀ (v : (Fin b ⊕ Fin m) → P.S) (z : (Fin b ⊕ Fin m) → ℕ),
      combine P l v (fun i => P.basic (v i,z i)) =
      combine P r v (fun i => P.basic (v i,z i)))
    (w : (Fin b ⊕ Fin m) → P.S × ℤ) :
    combine P l (Prod.fst ∘ w) (P.basic ∘ w) =
    combine P r (Prod.fst ∘ w) (P.basic ∘ w) :=
  sector P (combine_expr P l) (combine_expr P r) polynomial w

#print axioms wedge_expr
#print axioms sector
#print axioms graph_extension
end Laurent
end HigherReconstruction.ContactFormal.HKR.CF
