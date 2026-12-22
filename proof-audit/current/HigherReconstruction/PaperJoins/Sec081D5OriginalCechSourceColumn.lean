import HigherReconstruction.D5GeoCompletedChartMcKay
import Mathlib.Algebra.Algebra.Bilinear

set_option autoImplicit false

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.SourceColumn22
open GenericDoubleRoot Singular Weyl Cech
open Moment Moment.Transfer Moment.Transfer.GeometryMap.Reduction
open scoped TensorProduct
universe u

section Raw
variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]

/-- Restrict the existing left regular action; the source is the algebra, not End of the module. -/
private def actOn (e : A) : A →ₐ[R] Module.End R (Time.fixed (R:=R) (1:A) e) where
  toFun a := (Algebra.lmul R A a).restrict
    (p:=Time.fixed (R:=R) (1:A) e) (q:=Time.fixed (R:=R) (1:A) e) (by
      intro x hx
      have h : x*e=x := by simpa only [one_mul] using (Time.mem_fixed (R:=R) 1 e x).mp hx
      apply (Time.mem_fixed (R:=R) 1 e _).mpr
      change (1:A)*(a*x)*e=a*x
      rw [one_mul,mul_assoc,h])
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact zero_mul x.val
  map_add' a b := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact add_mul a b x.val
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact one_mul x.val
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact mul_assoc a b x.val
  commutes' r := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (Algebra.smul_def r x.val).symm

private def includeSlot (a e : A) (he : e*e=e) :
    Time.fixed (R:=R) a e →ₗ[R] Time.fixed (R:=R) (1:A) e :=
  (Time.fixed (R:=R) a e).subtype.codRestrict _ (by
    intro x
    have h := (Time.mem_fixed (R:=R) a e x.val).mp x.property
    apply (Time.mem_fixed (R:=R) 1 e _).mpr
    change (1:A)*x.val*e=x.val
    rw [one_mul]
    calc
      x.val*e=(a*x.val*e)*e := congrArg (fun w : A => w*e) h.symm
      _=(a*x.val)*(e*e) := mul_assoc _ _ _
      _=x.val := by rw [he,h])

private def projectSlot (a e : A) (ha : a*a=a) :
    Time.fixed (R:=R) (1:A) e →ₗ[R] Time.fixed (R:=R) a e :=
  (Algebra.lmul R A a).restrict
    (p:=Time.fixed (R:=R) (1:A) e) (q:=Time.fixed (R:=R) a e) (by
      intro x hx
      have h : x*e=x := by simpa only [one_mul] using (Time.mem_fixed (R:=R) 1 e x).mp hx
      apply (Time.mem_fixed (R:=R) a e _).mpr
      change a*(a*x)*e=a*x
      rw [← mul_assoc a a x, ha, mul_assoc, h])

private theorem slotRetract (a e : A) (ha : a*a=a) (he : e*e=e)
    (x : Time.fixed (R:=R) a e) :
    projectSlot (R:=R) a e ha (includeSlot (R:=R) a e he x)=x := by
  apply Subtype.ext
  change a*x.val=x.val
  have h := (Time.mem_fixed (R:=R) a e x.val).mp x.property
  calc
    a*x.val=a*(a*x.val*e) := congrArg (fun w : A => a*w) h.symm
    _=(a*a)*x.val*e := by simp only [mul_assoc]
    _=x.val := by rw [ha,h]
end Raw

attribute [local instance] centralAlg
attribute [local instance high] Algebra.toModule

variable {K Γ : Type u} [Field K] [Ring Γ] [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
variable (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)
local notation "Z₀" => centralRing K
local notation "F₀" => (Z₀ ⊗[Ambient K] Γ)
local notation "V₅" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Moment.V

abbrev vertex (k : Option V₅) : F₀ := (1:Z₀) ⊗ₜ[Ambient K] (T.E k)
abbrev freeColumn : Submodule Z₀ F₀ := Time.fixed (R:=Z₀) (1:F₀) (vertex T none)
abbrev slot (k : Option V₅) : Submodule Z₀ F₀ := Time.fixed (R:=Z₀) (vertex T k) (vertex T none)

theorem finite_slot (k : V₅) : slot T (some k) = centralColumn (K:=K) T.E k := rfl

private theorem idem (k : Option V₅) : vertex T k * vertex T k = vertex T k := by
  let f : Γ →+* F₀ := Algebra.TensorProduct.includeRight.toRingHom
  have h : T.E k * T.E k = T.E k := by simpa only [if_pos rfl] using T.ortho k k
  exact ((f.map_mul _ _).symm).trans (congrArg f h)

/-- The original F₀ acts on its own free column by left multiplication. -/
def push : F₀ →ₐ[Z₀] Module.End Z₀ (freeColumn T) := actOn (R:=Z₀) (vertex T none)
def inc (k : Option V₅) : slot T k →ₗ[Z₀] freeColumn T :=
  includeSlot (R:=Z₀) (vertex T k) (vertex T none) (idem T none)
def proj (k : Option V₅) : freeColumn T →ₗ[Z₀] slot T k :=
  projectSlot (R:=Z₀) (vertex T k) (vertex T none) (idem T k)

theorem push_val (a : F₀) (x : freeColumn T) :
    (push T a x).val = a*x.val := rfl

theorem inc_val (k : Option V₅) (x : slot T k) :
    (inc T k x).val = x.val := rfl

theorem proj_val (k : Option V₅) (x : freeColumn T) :
    (proj T k x).val = vertex T k*x.val := rfl

theorem six_projectors (k : Option V₅) :
    (proj T k).comp (inc T k) = LinearMap.id ∧
      push T (vertex T k) = (inc T k).comp (proj T k) := by
  constructor
  · apply LinearMap.ext
    intro x
    exact slotRetract (R:=Z₀) (vertex T k) (vertex T none) (idem T k) (idem T none) x
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (push T (vertex T k) x).val = (inc T k (proj T k x)).val
    rw [push_val, inc_val, proj_val]

def freeOne : freeColumn T :=
  ⟨vertex T none,(Time.mem_fixed (R:=Z₀) 1 _ _).mpr (by rw [one_mul,idem])⟩

/-- This is the section used by push_bijective: j_s is just this original subtype. -/
theorem section_read (x : freeColumn T) :
    (push T ((freeColumn T).subtype x)) (freeOne T) = x := by
  apply Subtype.ext
  rw [push_val]
  change x.val * vertex T none = x.val
  simpa only [one_mul] using (Time.mem_fixed (R:=Z₀) 1 _ _).mp x.property

#print axioms finite_slot
#print axioms push_val
#print axioms six_projectors
#print axioms section_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.SourceColumn22
end
