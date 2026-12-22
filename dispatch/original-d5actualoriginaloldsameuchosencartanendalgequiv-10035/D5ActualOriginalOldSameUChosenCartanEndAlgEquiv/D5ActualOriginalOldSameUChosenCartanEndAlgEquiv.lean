import D5ActualOriginalOldSameUChosenWireScalar
import D5ActualOriginalSixGlobalBaseScalarReads
import D5ActualWholeCentralOriginalMarkedCBH

/-! The actual two-leg chosen End equivalence is Cartan-linear.
Both algebra structures are the geometric contractions already
used in §8. In particular the old dictionary is exactly the one in
the marked Cartan presentation, regardless of whether it is supplied. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMNamedSixFaithfulTarget
open HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

open HROriginalFirstWire HROriginalKMSixArcContraction
open HROriginalKMOriginalCartanBase HROriginalKMOriginalWireArcScalarSquare HROriginalKMArcGammaTarget

variable (U : (independentOldRawScheme K).Modules)

def nativeD5OriginalOldSameUChosenCartanEndAlgEquiv :
    let T := NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U
    letI := nativeActualOldCartanEndAlgebra U
    letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) T
    End U ≃ₐ[OriginalParameters K] End T := by
  let G := nativeD5IndependentOldActualGraphInput K
  let T := G.nativeChosenBundle U
  letI := nativeActualOldCartanEndAlgebra U
  letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) T
  refine { G.nativeChosenEndEquiv U with commutes' := ?_ }
  intro b
  change G.nativeChosenEndEquiv U
    (nativeActualGlobalEnd_scalarRingHom U
      (nativeActualContractionGammaHom (independentOldRawWireProjection K) (originalBToSurface K b))) =
    nativeActualGlobalEnd_scalarRingHom T
      (nativeActualContractionGammaHom (nativeD5SixToActualCartan K) b)
  rw [nativeD5SixToActualCartan_gamma_reads K]
  exact nativeD5OriginalOldSameUChosenEndEquiv_wire K U (originalBToSurface K b)

theorem nativeD5OriginalOldSameUChosenCartanEndAlgEquiv_apply (f : End U) :
    nativeD5OriginalOldSameUChosenCartanEndAlgEquiv K U f =
      (nativeD5IndependentOldActualGraphInput K).nativeChosenEndEquiv U f :=
  rfl

#print axioms nativeD5OriginalOldSameUChosenCartanEndAlgEquiv
#print axioms nativeD5OriginalOldSameUChosenCartanEndAlgEquiv_apply
end HigherReconstruction.D5ActualAffine
end
