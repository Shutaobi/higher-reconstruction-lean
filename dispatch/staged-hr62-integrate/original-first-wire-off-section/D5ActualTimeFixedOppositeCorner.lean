import HigherReconstruction.D5GeoCechColumnQuotient
import Mathlib.Algebra.Algebra.Opposite

/-! A completed End column, evaluated in the composition convention,
is the *opposite-oriented* central McKay corner in the traversal
convention.  Its source and target idempotents are exchanged. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open MulOpposite
universe u
variable {R E P : Type u} [CommRing R] [Ring E] [Algebra R E]
  [Ring P] [Algebra R P]

def fixedOppositeLinearEquiv (a b : E) :
    fixed (R := R) a b ≃ₗ[R] fixed (R := R) (op b) (op a) where
  toFun x := ⟨op x.val, (mem_fixed _ _ _).mpr (by
    apply unop_injective
    change a * (x.val * b) = x.val
    simpa only [mul_assoc] using (mem_fixed _ _ _).mp x.property)⟩
  invFun x := ⟨unop x.val, (mem_fixed _ _ _).mpr (by
    have h := congrArg unop ((mem_fixed _ _ _).mp x.property)
    change a * (unop x.val * b) = unop x.val at h
    simpa only [mul_assoc] using h)⟩
  left_inv x := Subtype.ext (unop_op x.val)
  right_inv x := Subtype.ext (op_unop x.val)
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def fixedMarkedAlgEquiv (φ : E ≃ₐ[R] P) (a b : E) :
    fixed (R := R) a b ≃ₗ[R] fixed (R := R) (φ a) (φ b) where
  toFun x := ⟨φ x.val, (mem_fixed _ _ _).mpr (by
    simpa only [map_mul] using congrArg φ ((mem_fixed _ _ _).mp x.property))⟩
  invFun y := ⟨φ.symm y.val, (mem_fixed _ _ _).mpr (by
    apply φ.injective
    simpa only [map_mul, AlgEquiv.apply_symm_apply] using (mem_fixed _ _ _).mp y.property)⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.val)
  right_inv x := Subtype.ext (φ.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add φ x.val y.val)
  map_smul' r x := Subtype.ext (map_smul φ.toLinearMap r x.val)

def fixedOppositeMarkedAlgEquiv (φ : Eᵐᵒᵖ ≃ₐ[R] P) (ei e0 : E) :
    fixed (R := R) ei e0 ≃ₗ[R] fixed (R := R) (φ (op e0)) (φ (op ei)) :=
  (fixedOppositeLinearEquiv ei e0).trans (fixedMarkedAlgEquiv φ (op e0) (op ei))

theorem fixedOppositeMarkedAlgEquiv_reads (φ : Eᵐᵒᵖ ≃ₐ[R] P) (ei e0 : E)
    (x : fixed (R := R) ei e0) : (fixedOppositeMarkedAlgEquiv φ ei e0 x).val = φ (op x.val) := rfl

#print axioms fixedOppositeLinearEquiv
#print axioms fixedMarkedAlgEquiv
#print axioms fixedOppositeMarkedAlgEquiv_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
end
