import D5ActualOriginalRawChosenWireProjection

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

def nativeIso : literalSixChartScheme K ≅ G.carrier :=
  nativeD5OriginalRawChosenBundleIso G.cuts G.dense G.dense_reads G.faithful

theorem nativeIso_ambient :
    (G.nativeIso).hom ≫ G.ambient = originalRawGraphToGluedAmbient K :=
  nativeD5OriginalRawChosenBundleIso_reads_graph G.cuts G.dense G.dense_reads G.faithful

theorem nativeIso_dense :
    originalSixDenseLanding K ≫ (G.nativeIso).hom = G.dense :=
  nativeD5OriginalRawChosenBundleIso_reads_dense G.cuts G.dense G.dense_reads G.faithful

theorem nativeIso_wire :
    (G.nativeIso).hom ≫ G.wire = originalSixWireProjection K := by
  have h : (G.nativeIso).inv ≫ originalSixWireProjection K = G.wire :=
    nativeD5OriginalRawChosenWireProjection_eq_original G.cuts G.dense G.dense_reads G.faithful
      G.wire G.wire_reads
  exact (congrArg (fun f => (G.nativeIso).hom ≫ f) h.symm).trans
    (Iso.hom_inv_id_assoc (G.nativeIso) (originalSixWireProjection K))

#print axioms nativeIso_ambient
#print axioms nativeIso_dense
#print axioms nativeIso_wire
end NativeD5NamedOldGraphInput
end HigherReconstruction.D5ActualAffine
end
