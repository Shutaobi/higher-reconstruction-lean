import HROriginalKMOriginalRawClosureCompetitorIso

/-! Choose the witnessed comparison with the independently presented
original graph, retaining both exact structure reads. This is not an
extra assumption of an isomorphism: the precise actual candidate and
its injective dense chart readings are the only geometric inputs. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawWholeDenseAgreement
open HROriginalKMOriginalRawClosureCandidate HROriginalKMOriginalRawClosureCompetitorIso
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawAmbientGlue HROriginalKMRawAllExactPullbacks
universe u
variable {K : Type u} [Field K] [CharZero K]
variable {Z : Scheme.{u}} {i : Z ⟶ literalOriginalRawAmbient K} (C : Candidate K i)
variable (v : NativeOriginalDenseScheme K ⟶ Z)
variable (hv : v ≫ i = originalSixDenseLanding K ≫ originalRawGraphToGluedAmbient K)
variable (read : ∀ a : OriginalPublishedFrameIndex, Function.Injective (originalCandidateChartDenseRead C v hv a))

def nativeD5OriginalRawChosenBundleIso : literalSixChartScheme K ≅ Z :=
  (originalRawGraph_iso_of_same_dense_affine_readings C v hv read).choose

theorem nativeD5OriginalRawChosenBundleIso_reads_graph :
    (nativeD5OriginalRawChosenBundleIso C v hv read).hom ≫ i = originalRawGraphToGluedAmbient K :=
  (originalRawGraph_iso_of_same_dense_affine_readings C v hv read).choose_spec.1

theorem nativeD5OriginalRawChosenBundleIso_reads_dense :
    originalSixDenseLanding K ≫ (nativeD5OriginalRawChosenBundleIso C v hv read).hom = v :=
  (originalRawGraph_iso_of_same_dense_affine_readings C v hv read).choose_spec.2

theorem nativeD5OriginalRawChosenBundleIso_over_target {R : CommRingCat.{u}}
    (γ : literalOriginalRawAmbient K ⟶ Spec R) :
    (nativeD5OriginalRawChosenBundleIso C v hv read).inv ≫ (originalRawGraphToGluedAmbient K ≫ γ) =
      i ≫ γ := by
  let ε := nativeD5OriginalRawChosenBundleIso C v hv read
  change ε.inv ≫ (originalRawGraphToGluedAmbient K ≫ γ) = i ≫ γ
  have h : ε.hom ≫ i = originalRawGraphToGluedAmbient K :=
    nativeD5OriginalRawChosenBundleIso_reads_graph C v hv read
  rw [← h, ← Category.assoc, ← Category.assoc, ε.inv_hom_id, Category.id_comp]

#print axioms nativeD5OriginalRawChosenBundleIso
#print axioms nativeD5OriginalRawChosenBundleIso_reads_graph
#print axioms nativeD5OriginalRawChosenBundleIso_reads_dense
#print axioms nativeD5OriginalRawChosenBundleIso_over_target
end HigherReconstruction.D5ActualAffine
end
