import D5ActualOriginalOldSameUBundleEquivalence
import D5ActualBundleTransportZeroMorphism
import D5ActualModuleSelfExtensionTransportExact

/-! Apply a splitting theorem for the one genuine old U to an
ordinary exact self-extension of its literal native transport.
The middle object is carried by the actual inverse module functor
and the exact sequence is reflected, not assumed on a model. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalOldSameUBundleEquivalence_map_zero
    (M N : (independentOldRawScheme K).Modules) :
    (nativeD5OriginalOldSameUBundleEquivalence K).functor.map (0 : M ⟶ N) = 0 := by
  let G := nativeD5IndependentOldActualGraphInput K
  let F := nativeActualBundleTransportAlongIso G.independentIso
  let H := nativeActualBundleTransportAlongIso (nativeToIndependentOldRawIso K)
  change H.map (F.map (0 : M ⟶ N)) = 0
  rw [nativeActualBundleTransportAlongIso_map_zero, nativeActualBundleTransportAlongIso_map_zero]

theorem nativeD5OriginalOldSameUExt_splits_of_actualOldSplitting
    (U : (independentOldRawScheme K).Modules)
    (oldSplit : ∀ S : NativeActualModuleSelfExtension U, S.Splits)
    (S : NativeActualModuleSelfExtension ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) :
    S.Splits := by
  let e := nativeD5OriginalOldSameUBundleEquivalence K
  let F := e.functor
  let M := e.inverse.obj S.middle
  let w : F.obj M ≅ S.middle := e.counitIso.app S.middle
  let zero := nativeD5OriginalOldSameUBundleEquivalence_map_zero K
  let S₀ := NativeActualModuleSelfExtension.inverseExtension F S w zero
  exact NativeActualModuleSelfExtension.splits_of_inverseSplits F S w zero (oldSplit S₀)

#print axioms nativeD5OriginalOldSameUBundleEquivalence_map_zero
#print axioms nativeD5OriginalOldSameUExt_splits_of_actualOldSplitting
end HigherReconstruction.D5ActualAffine
end
