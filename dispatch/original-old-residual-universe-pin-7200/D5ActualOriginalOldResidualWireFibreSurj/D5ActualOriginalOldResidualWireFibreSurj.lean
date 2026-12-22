import D5ActualOriginalOldResidualWireFibreZ
import D5ActualOriginalOldPivotPQGenerated

/-! The same two old p,q generate the actual residual affine fibre
over its old Wire point. No later Cartan arc or flatness of this
field map is used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
open W4Universal UniversalResidual HROriginalKMOriginalCartanBase HROriginalSecondChartOriginalSurface
open HROriginalResidualOffWireReads HROriginalOldWireFieldFibre
open scoped TensorProduct
universe u
variable {K F : Type u} [Field K] [Field F]
variable (r : Fin 5) (rho : HROriginalWireBase.Surface K →+* F)

abbrev OriginalOldResidualField : Type u :=
  OriginalOldWireAffineField (originalPivotSurfaceScalar K r) rho

def originalOldResidualFieldMap : MvPolynomial Bool F →+* OriginalOldResidualField r rho :=
  originalResidualFibreMap r
    (originalOldWireAffineField_scalar (originalPivotSurfaceScalar K r) rho)
    (originalOldWireAffineField_source (originalPivotSurfaceScalar K r) rho)

theorem originalOldResidualFieldMap_surjective : Function.Surjective (originalOldResidualFieldMap r rho) := by
  let S := HROriginalWireBase.Surface K
  letI : Algebra S F := rho.toAlgebra
  letI : Algebra S (EAt K r) := (originalPivotSurfaceScalar K r).toAlgebra
  let g : MvPolynomial Bool F →+* OriginalOldResidualField r rho :=
    actualFibreTensorPolynomial (S := S) (F := F) (originalOldPivotCoordinate K r)
  have hg : Function.Surjective g :=
    actualFibreTensorPolynomial_surjective (S := S) (F := F)
      (originalBToSurface K) (originalOldPivotCoordinate K r) (originalOldPivotCoordinate_generated K r)
  have he : originalOldResidualFieldMap r rho = g := by
    apply MvPolynomial.ringHom_ext
    · intro a
      calc
        _ = originalOldWireAffineField_scalar (originalPivotSurfaceScalar K r) rho a :=
          MvPolynomial.eval₂Hom_C _ _ _
        _ = _ := (MvPolynomial.eval₂Hom_C _ _ _).symm
    · intro j
      let v := originalOldWireAffineField_source (originalPivotSurfaceScalar K r) rho
      calc
        _ = (if j then v (qAt K r) else v (pAt K r)) := MvPolynomial.eval₂Hom_X' _ _ _
        _ = v (originalOldPivotCoordinate K r j) := by cases j <;> rfl
        _ = _ := (MvPolynomial.eval₂Hom_X' _ _ _).symm
  rw [he]
  exact hg

#print axioms originalOldResidualFieldMap_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
