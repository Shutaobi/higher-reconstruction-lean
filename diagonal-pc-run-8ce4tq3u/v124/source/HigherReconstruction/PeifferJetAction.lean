import HigherReconstruction.ContactAdicUnit

/-! # Contact transformations in linear coordinates
Instead of semidirect-product coordinates, use their faithful action
T(x)=u σ(x). Both T and its inverse are recorded. The sole quadratic
equations T(xy)T(1)=T(x)T(y) recover the two factors, without inverting
an unspecified determinant and without including a non-affine condition.
This works even on the degenerate order-zero quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

def Shape (T : A →ₗ[k] A) : Prop :=
  ∀ x y : A, T (x*y) * T 1 = T x * T y

theorem Shape.comp {T U : A →ₗ[k] A} (t : Shape T) (u : Shape U) : Shape (T.comp U) := by
  intro x y
  change T (U (x*y)) * T (U 1) = T (U x) * T (U y)
  rw [← t,← t (U x),u]

def group (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A] :
    Subgroup (A ≃ₗ[k] A) where
  carrier := {g | Shape g.toLinearMap ∧ Shape g.symm.toLinearMap}
  one_mem' := by
    constructor <;> intro x y <;> exact mul_one (x*y)
  mul_mem' := fun {_ _} h l => ⟨h.1.comp l.1,l.2.comp h.2⟩
  inv_mem' := fun {_} h => ⟨h.2,h.1⟩

namespace Element
variable (g : group k A)

theorem unit : IsUnit (g.val 1) := by
  obtain ⟨x,hx⟩ := g.val.surjective 1
  let h := g.property.1 x x
  change g.val (x*x) * g.val 1 = g.val x * g.val x at h
  rw [hx,mul_one,mul_comm] at h
  exact ⟨⟨_,_,h,(mul_comm _ _).trans h⟩,rfl⟩

def weight : Aˣ := (unit g).unit

@[simp] theorem weight_val : (weight g).val = g.val 1 := rfl

def normalize : A ≃ₐ[k] A :=
  let e := (g.val.trans ((LinearEquiv.smulOfUnit (R:=A) (M:=A) (weight g)⁻¹).restrictScalars k))
  AlgEquiv.ofLinearEquiv e (by
    change ((weight g)⁻¹).val * g.val 1 = 1
    exact (weight g).inv_val) (by
    intro x y
    change ((weight g)⁻¹).val * g.val (x*y) =
      ((weight g)⁻¹).val * g.val x * (((weight g)⁻¹).val * g.val y)
    have h : g.val (x*y) * (weight g).val = g.val x * g.val y := g.property.1 x y
    rw [mul_mul_mul_comm,← h,mul_assoc, mul_comm (g.val (x*y)),← mul_assoc ((weight g)⁻¹).val (weight g).val,Units.inv_mul,one_mul])

theorem action (x : A) : normalize g x * (weight g).val = g.val x := by
  change ((weight g)⁻¹).val * g.val x * (weight g).val = _
  rw [mul_right_comm,Units.inv_mul,one_mul]

end Element
#print axioms Element.action
end HigherReconstruction.ContactDescent

