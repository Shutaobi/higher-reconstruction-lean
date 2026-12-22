import HigherReconstruction.DiagonalJointError
import HigherReconstruction.DiagonalJointComparison

/-!
# Exact native criterion to finish the already defined comparison

A homogeneous relative corestriction is extended through the
original filtered retraction. If its differential is the literal
relative error on the original input words, subtracting that very
boundary gives a strictly commuting pair on the same native
cycles. The graph prism still has to furnish that differential.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.BarArrow.Contraction
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open Arity
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h} {F : BarArrow X Y}
variable (L : Contraction F)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7100

def auditNativeRelativeLift (p : ℤ) (R : Words k A →ₗ[k] Words k B) : Op k B :=
  Arity.lift h p (R.comp L.G)

theorem audit_native_relative_lift_form {R : Words k A →ₗ[k] Words k B}
    (H : Shift g h p R) : Form h p (L.auditNativeRelativeLift p R) := by
  apply lift_form
  intro i v hv
  exact H (L.gradeG hv)

theorem audit_native_relative_lift_read (R : Words k A →ₗ[k] Words k B)
    (v : Words k A) :
    corestrict (L.auditNativeRelativeLift p R (F.f v)) = corestrict (R v) := by
  unfold auditNativeRelativeLift
  rw [lift_read,LinearMap.comp_apply,L.retract]

theorem audit_native_comparison_of_corestrict_boundary (a : X.cycles p) (b : Y.cycles p)
    (D : Op k B) (HD : Form h (p-1) D)
    (H : ∀ v : Words k A, corestrict (Y.diff (p-1) D (F.f v)) =
      corestrict (F.error a.val b.val v)) :
    L.equiv p (X.cls p a) = Y.cls p b := by
  let z : Y.cycles p := ⟨Y.diff (p-1) D,Y.boundary_mem HD⟩
  have hz : Y.cls p z=0 := (Y.cls_zero z).mpr ⟨D,HD,rfl⟩
  have J : F.Joint a.val (b-z).val := (L.joint_iff a.property.1 (b-z).property.1).mpr (by
    intro v
    have hv := H v
    rw [error_apply,map_sub] at hv
    change corestrict (b.val (F.f v) - Y.diff (p-1) D (F.f v)) = corestrict (F.f (a.val v))
    rw [map_sub,hv,sub_sub_cancel])
  calc
    L.equiv p (X.cls p a) = Y.cls p (b-z) := L.spec J
    _ = Y.cls p b := (map_sub (Y.cls p) b z).trans (by rw [hz,sub_zero])

theorem audit_native_comparison_of_relative_lift (a : X.cycles p) (b : Y.cycles p)
    (R : Words k A →ₗ[k] Words k B) (HR : Shift g h (p-1) R)
    (H : ∀ v : Words k A,
      corestrict (Y.diff (p-1) (L.auditNativeRelativeLift (p-1) R) (F.f v)) =
        corestrict (F.error a.val b.val v)) :
    L.equiv p (X.cls p a) = Y.cls p b :=
  L.audit_native_comparison_of_corestrict_boundary a b _ (L.audit_native_relative_lift_form HR) H

#print axioms audit_native_relative_lift_form
#print axioms audit_native_relative_lift_read
#print axioms audit_native_comparison_of_corestrict_boundary
#print axioms audit_native_comparison_of_relative_lift
end HigherReconstruction.Characteristic.BarArrow.Contraction
end
