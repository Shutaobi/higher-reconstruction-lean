import D5ActualNamedOldClosureIndependentCartan
import D5ActualIndependentOldChosenBundlePullbackUnits
import D5ActualTransportOriginalPointwiseFrames
import D5ActualBundleTransportEndEquiv
import D5ActualSchemeAffineQCFullSubcategory
import D5ActualOriginalSixSpecChartScalars

/-! Carry one supplied old bundle on the named scheme into the exact
independent-old and native-six sheaves used by the End arguments. The
finite local frame input is on that single bundle. No perverse
projectivity, RΓ comparison, or positive vanishing is asserted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5NamedOldGraphInput
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
universe u
variable {K : Type u} [Field K] [CharZero K] (G : NativeD5NamedOldGraphInput K)
variable (U : G.carrier.Modules)

def independentChosenBundle : (independentOldRawScheme K).Modules :=
  (nativeActualBundleTransportAlongIso G.independentIso).obj U

abbrev nativeChosenBundle : (literalSixChartScheme K).Modules :=
  nativeD5IndependentOldTransportedBundle K (G.independentChosenBundle U)

def nativeChosenUnit :
    NativeActualRelativeSectionUnit
      ((nativeToIndependentOldRawIso K).hom ≫ (G.independentIso).hom)
      U (G.nativeChosenBundle U) :=
  (nativeActualBundleTransportIsoUnit G.independentIso U).alongComposite
    (nativeActualBundleTransportIsoUnit (nativeToIndependentOldRawIso K) (G.independentChosenBundle U))

def nativeChosenEndEquiv : End U ≃+* End (G.nativeChosenBundle U) :=
  (nativeActualTransportEndEquiv G.independentIso U).trans
    (nativeActualTransportEndEquiv (nativeToIndependentOldRawIso K) (G.independentChosenBundle U))

theorem nativeChosenEndEquiv_reads (f : End U) :
    G.nativeChosenEndEquiv U f =
      (nativeActualBundleTransportAlongIso (nativeToIndependentOldRawIso K)).map
        ((nativeActualBundleTransportAlongIso G.independentIso).map f) := rfl

theorem nativeChosenBundle_pointwise
    (point : NativeActualTPointwiseSplit U (⊤ : G.carrier.Opens)) (a : Fin 6) :
    NativeActualTPointwiseSplit (G.nativeChosenBundle U) (nativeD5OriginalSixOrderedAtlas K a) :=
  nativeD5OriginalTransportedBundle_pointwiseSix K (nativeToIndependentOldRawIso K)
    (nativeActualTransportPointwiseFrames_top G.independentIso point) a

def nativeChosenQCModule (point : NativeActualTPointwiseSplit U (⊤ : G.carrier.Opens)) :
    NativeActualQCModules (literalSixChartScheme K) :=
  nativeActualQCModule_of_pointwiseCover (G.nativeChosenBundle U) (nativeD5OriginalSixOrderedAtlas K)
    (nativeD5OriginalSixOrderedAtlas_cover K) (G.nativeChosenBundle_pointwise U point)

theorem nativeChosenQCModule_obj (point : NativeActualTPointwiseSplit U (⊤ : G.carrier.Opens)) :
    (G.nativeChosenQCModule U point).obj = G.nativeChosenBundle U := rfl

#print axioms nativeChosenUnit
#print axioms nativeChosenEndEquiv_reads
#print axioms nativeChosenBundle_pointwise
#print axioms nativeChosenQCModule_obj
end HigherReconstruction.D5ActualAffine.NativeD5NamedOldGraphInput
end
