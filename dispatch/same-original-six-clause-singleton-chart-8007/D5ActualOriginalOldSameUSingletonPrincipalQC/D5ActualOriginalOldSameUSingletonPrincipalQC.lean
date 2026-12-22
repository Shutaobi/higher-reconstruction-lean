import D5ActualOriginalCechTopSingletonNamedChart
import D5ActualOriginalChosenMeetRetractsStacksInput

/-! The principal-open sheaf test for the actual old End coefficient
on each named original chart. Finite local retracts are still inputs
on that exact old U, not evidence of a new choice. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas

universe u
variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)

theorem nativeD5OriginalOldSameUEnd_singletonPrincipalLocalizes
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n))) (a : Fin 6) :
    let P := nativeD5OriginalCechTopSingletonNamedSpec K a
    let j := P.incl
    letI : IsOpenImmersion j := P.isOpen
    ∀ f : P.A, NativeActualModuleLocalizes j.opensRange
      (nativeActualChartBasicOpen j f) (nativeActualChartBasicOpen_le j f)
      (nativeActualMeetEndModuleSheaf (nativeD5OriginalChosenBundleOnLiteralSix K U))
      (Submonoid.powers ((nativeActualChartRingIso j).inv f)) := by
  let P := nativeD5OriginalCechTopSingletonNamedSpec K a
  letI : IsOpenImmersion P.incl := P.isOpen
  intro f
  exact (nativeD5OriginalChosenEndAffineQC_of_oldMeetRetracts K U localRetracts) P.incl f

#print axioms nativeD5OriginalOldSameUEnd_singletonPrincipalLocalizes
end HigherReconstruction.D5ActualAffine
end
