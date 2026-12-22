import D5ActualKMSpinPlusWallV2AmbientPushout
import D5ActualKMSpinPlusWallV2AxisReadsOriginal
import D5ActualWallVPlaneAxisKernel

/-! The actual native wall chart is the verified same-EAt pushout;
its original V₂ curve arrow is the regular principal q-1 quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

theorem actualKMSpinPlusWallV2PlaneAxis_ker :
    RingHom.ker (actualKMSpinPlusWallV2PlaneAxis K) =
      Ideal.span ({MvPolynomial.X true - 1} : Set (ActualKMSpinPlusWallVPlane K)) :=
  actualWallVPlaneAxisMap_ker _

theorem actualKMSpinPlusWallV2PlaneAxis_surjective :
    Function.Surjective (actualKMSpinPlusWallV2PlaneAxis K) :=
  actualWallVPlaneAxisMap_surjective _

theorem actualKMSpinPlusWallV2PlaneAxis_regular :
    IsLeftRegular (MvPolynomial.X true - (1 : ActualKMSpinPlusWallVPlane K)) :=
  actualWallVPlaneAxis_regular

#print axioms actualKMSpinPlusWallV2PlaneAxis_ker
#print axioms actualKMSpinPlusWallV2PlaneAxis_surjective
#print axioms actualKMSpinPlusWallV2PlaneAxis_regular
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
