import HigherReconstruction.PeifferJetAction

/-! # Restriction to a preserved quotient -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

namespace Element
variable {B : Type w} [CommRing B] [Algebra k B]
    (π : A →ₐ[k] B) (s : Function.Surjective π)
    (g : group k A)

def Preserves : Prop := ∀ x, π x = 0 → π (g.val x) = 0

def Both : Prop := Preserves π g ∧ Preserves π g⁻¹

theorem congr {x y} (h : Preserves π g) (pxy : π x = π y) : π (g.val x) = π (g.val y) := by
  have l := h (x - y) (by rw [map_sub,pxy,sub_self])
  rwa [map_sub,map_sub,sub_eq_zero] at l

def dropFun (y : B) : B := π (g.val (Function.surjInv s y))

theorem dropFun_apply (h : Preserves π g) (x : A) :
    dropFun π s g (π x) = π (g.val x) :=
  congr π g h (Function.surjInv_eq s _)

def dropLinear (h : Preserves π g) : B →ₗ[k] B where
  toFun := dropFun π s g
  map_add' x y := by
    obtain ⟨x,rfl⟩ := s x
    obtain ⟨y,rfl⟩ := s y
    rw [← map_add,dropFun_apply π s g h,dropFun_apply π s g h,dropFun_apply π s g h,
      map_add,map_add]
  map_smul' t x := by
    obtain ⟨x,rfl⟩ := s x
    rw [← map_smul,dropFun_apply π s g h,dropFun_apply π s g h,map_smul,map_smul]
    rfl

theorem dropLinear_apply (h : Preserves π g) (x : A) :
    dropLinear π s g h (π x) = π (g.val x) :=
  dropFun_apply π s g h x

theorem dropLinear_shape (h : Preserves π g) : Shape (dropLinear π s g h) := by
  intro x y
  obtain ⟨x,rfl⟩ := s x
  obtain ⟨y,rfl⟩ := s y
  rw [← map_mul π,← map_one π,dropLinear_apply,dropLinear_apply,dropLinear_apply,
    dropLinear_apply,← map_mul π,← map_mul π]
  exact congrArg π (g.property.1 x y)

def descend (h : Both π g) : group k B :=
  ⟨LinearEquiv.ofLinear (dropLinear π s g h.1) (dropLinear π s g⁻¹ h.2)
    (by
      ext b
      obtain ⟨x,rfl⟩ := s b
      change dropLinear π s g h.1 (dropLinear π s g⁻¹ h.2 (π x)) = π x
      rw [dropLinear_apply,dropLinear_apply]
      exact congrArg π (g.val.apply_symm_apply x))
    (by
      ext b
      obtain ⟨x,rfl⟩ := s b
      change dropLinear π s g⁻¹ h.2 (dropLinear π s g h.1 (π x)) = π x
      rw [dropLinear_apply,dropLinear_apply]
      exact congrArg π (g.val.symm_apply_apply x)),
    dropLinear_shape π s g h.1,dropLinear_shape π s g⁻¹ h.2⟩

@[simp] theorem descend_apply (h : Both π g) (x : A) :
    (descend π s g h).val (π x) = π (g.val x) :=
  dropLinear_apply π s g h.1 x

theorem descend_weight (h : Both π g) :
    Units.map π.toMonoidHom (weight g) = weight (descend π s g h) := by
  apply Units.ext
  change π (g.val 1) = (descend π s g h).val 1
  rw [← descend_apply π s g h,map_one]

theorem descend_normalize (h : Both π g) (x : A) :
    π (normalize g x) = normalize (descend π s g h) (π x) := by
  apply (weight (descend π s g h)).isUnit.mul_right_cancel
  rw [action,descend_apply,← descend_weight]
  change π (normalize g x) * π (weight g).val = _
  rw [← map_mul,action]

end Element
#print axioms Element.descend_normalize
end HigherReconstruction.ContactDescent

