import D5ActualOriginalRawChosenBundleIso

/-! The exact raw graph comparison preserves the same lifted
contraction whenever the two genuine contraction maps have the same
polynomial coordinates. The actual raw ambient need not lie in the
hypersurface: the common lower projection is only to Spec R. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawWholeDenseAgreement
open HROriginalKMOriginalRawClosureCandidate
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawAmbientGlue HROriginalKMRawAllExactPullbacks
universe u
variable {K : Type u} [Field K] [CharZero K]
variable {Z : Scheme.{u}} {i : Z ⟶ literalOriginalRawAmbient K} (C : Candidate K i)
variable (v : NativeOriginalDenseScheme K ⟶ Z)
variable (hv : v ≫ i = originalSixDenseLanding K ≫ originalRawGraphToGluedAmbient K)
variable (read : ∀ j : OriginalPublishedFrameIndex, Function.Injective (originalCandidateChartDenseRead C v hv j))

theorem nativeD5OriginalRawChosenBundleIso_over_liftedTarget {R S : CommRingCat.{u}}
    (γ : literalOriginalRawAmbient K ⟶ Spec R) (a : R ⟶ S) [Mono (Spec.map a)]
    (π : literalSixChartScheme K ⟶ Spec S) (π' : Z ⟶ Spec S)
    (hπ : π ≫ Spec.map a = originalRawGraphToGluedAmbient K ≫ γ)
    (hπ' : π' ≫ Spec.map a = i ≫ γ) :
    (nativeD5OriginalRawChosenBundleIso C v hv read).inv ≫ π = π' := by
  let ε := nativeD5OriginalRawChosenBundleIso C v hv read
  apply (cancel_mono (Spec.map a)).mp
  calc
    (ε.inv ≫ π) ≫ Spec.map a = ε.inv ≫ (originalRawGraphToGluedAmbient K ≫ γ) := by
      rw [Category.assoc, hπ]
    _ = i ≫ γ := nativeD5OriginalRawChosenBundleIso_over_target C v hv read γ
    _ = π' ≫ Spec.map a := hπ'.symm

#print axioms nativeD5OriginalRawChosenBundleIso_over_liftedTarget
end HigherReconstruction.D5ActualAffine
end
