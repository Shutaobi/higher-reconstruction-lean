import HROriginalKMTensorUnitTarget
import D5ActualSchemeIsoAppRingEquiv
import D5ActualChartOuterBaseEndGlobalScalar

/-! Along a genuine scheme comparison over the same affine base,
the actual outer ring square is the tensor unit followed by the
actual structure-section ring isomorphism on the chosen open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorUnitTarget
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorUniversalTools
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B : Type u} [CommRing B]

def nativeActualIso_sameScalar_ringSquare
    (ε : X ≅ Y) (W : Y.Opens)
    (a : B →+* chartRing (⊤ : Y.Opens)) (a' : B →+* chartRing (⊤ : X.Opens))
    (h : ∀ b, ε.hom.appTop.hom (a b) = a' b) :
    NativeActualOuterRingSquare ε.hom W a a' := by
  let R : CommRingCat.{u} := Y.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing ε.hom W
  letI : Algebra B R := (nativeActualOpenBaseScalar a W).toAlgebra
  letI : Algebra R D := (ε.hom.app W).hom.toAlgebra
  let e : R ≃+* D := nativeActualIsoAppRingEquiv ε.symm W
  let w : (R ⊗[B] B) ≃+* D := (tensorUnitTargetEquiv B R).trans e
  have hr (r : R) : w (r ⊗ₜ[B] (1 : B)) = algebraMap R D r := by
    change e (tensorUnitToBase B R (tensorLeftRing B R B r)) = (ε.hom.app W).hom r
    rw [tensorUnitToBase_reads_left]
    rfl
  have hb (b : B) : w ((1 : R) ⊗ₜ[B] b) =
      nativeActualOpenBaseScalar a' (ε.hom ⁻¹ᵁ W) b := by
    change e (tensorUnitToBase B R (tensorRightRing B R B b)) =
      nativeActualOpenBaseScalar a' (ε.hom ⁻¹ᵁ W) b
    rw [tensorUnitToBase_reads_right]
    let q : chartRing (⊤ : X.Opens) →+* D :=
      nativeActualOpenRingRestriction ⊤ (ε.hom ⁻¹ᵁ W) le_top
    change (ε.hom.app W).hom (nativeActualOpenBaseScalar a W b) = q (a' b)
    exact (nativeActualStructurePullback_top_restriction ε.hom W (a b)).trans (congrArg q (h b))
  let F : (R ⊗[B] B) ≃ₐ[R] D :=
    { w with commutes' := hr }
  exact ⟨F, hb⟩

#print axioms nativeActualIso_sameScalar_ringSquare
end HigherReconstruction.D5ActualAffine
end
