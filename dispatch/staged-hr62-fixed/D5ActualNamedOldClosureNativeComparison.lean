import HROriginalKMOriginalRawClosureCompetitorIso
import D5ActualOriginalWireSurfacePolynomialMono

/-! Geometric input for identifying a separately named old resolution.
Its source, quotient charts and dense readings must be actual, not
a supplied comparison isomorphism. No cohomology assertion occurs
in this input or in the comparison below. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawWholeDenseAgreement
open HROriginalKMOriginalRawClosureCandidate HROriginalKMOriginalRawClosureCompetitorIso
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawAmbientGlue
open HROriginalKMRawAllExactPullbacks HROriginalKMOriginalRawAmbientOverPolynomial
open HROriginalKMNamedSixFaithfulTarget
universe u

structure NativeD5NamedOldGraphInput (K : Type u) [Field K] [CharZero K] where
  carrier : Scheme.{u}
  ambient : carrier ⟶ literalOriginalRawAmbient K
  wire : carrier ⟶ Spec (CommRingCat.of (HROriginalWireBase.Surface K))
  wire_reads : wire ≫ originalWireSurfaceToPolynomial K = ambient ≫ originalRawAmbientToPolynomial K
  cuts : Candidate K ambient
  dense : NativeOriginalDenseScheme K ⟶ carrier
  dense_reads : dense ≫ ambient = originalSixDenseLanding K ≫ originalRawGraphToGluedAmbient K
  faithful (a : OriginalPublishedFrameIndex) :
    Function.Injective (originalCandidateChartDenseRead cuts dense dense_reads a)

namespace NativeD5NamedOldGraphInput
variable {K : Type u} [Field K] [CharZero K] (G : NativeD5NamedOldGraphInput K)

theorem nativeIso_exists :
    ∃ e : literalSixChartScheme K ≅ G.carrier,
      e.hom ≫ G.ambient = originalRawGraphToGluedAmbient K ∧
        originalSixDenseLanding K ≫ e.hom = G.dense :=
  originalRawGraph_iso_of_same_dense_affine_readings G.cuts G.dense G.dense_reads G.faithful

def nativeIso : literalSixChartScheme K ≅ G.carrier := G.nativeIso_exists.choose

theorem nativeIso_ambient :
    (G.nativeIso).hom ≫ G.ambient = originalRawGraphToGluedAmbient K :=
  G.nativeIso_exists.choose_spec.1

theorem nativeIso_dense :
    originalSixDenseLanding K ≫ (G.nativeIso).hom = G.dense :=
  G.nativeIso_exists.choose_spec.2

theorem nativeIso_wire :
    (G.nativeIso).hom ≫ G.wire = originalSixWireProjection K := by
  let q := originalWireSurfaceToPolynomial K
  letI : Mono q := nativeD5OriginalWireSurfaceToPolynomial_mono K
  apply (cancel_mono q).mp
  calc
    _ = (G.nativeIso).hom ≫ (G.wire ≫ q) := Category.assoc _ _ _
    _ = (G.nativeIso).hom ≫ (G.ambient ≫ originalRawAmbientToPolynomial K) :=
      congrArg (fun f => (G.nativeIso).hom ≫ f) G.wire_reads
    _ = ((G.nativeIso).hom ≫ G.ambient) ≫ originalRawAmbientToPolynomial K :=
      (Category.assoc _ _ _).symm
    _ = originalRawGraphToGluedAmbient K ≫ originalRawAmbientToPolynomial K :=
      congrArg (fun f => f ≫ originalRawAmbientToPolynomial K) G.nativeIso_ambient
    _ = _ := originalRawGraph_over_polynomial K

#print axioms nativeIso_ambient
#print axioms nativeIso_dense
#print axioms nativeIso_wire
end NativeD5NamedOldGraphInput
end HigherReconstruction.D5ActualAffine
end
