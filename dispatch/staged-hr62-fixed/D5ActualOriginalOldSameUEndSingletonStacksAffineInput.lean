import D5ActualOriginalOldSameUSingletonPrincipalQC
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Affineness and the existing principal-localization test for the
literal degree-zero opening of the six-chart Čech complex. The leaf
supplies geometric input to Stacks 01XB, not a cohomology conclusion. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas

universe u
variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)

theorem nativeD5OriginalCechDegreeZeroWindow_isAffine (s : Intersection 6 0) :
    IsAffineOpen (nativeD5OriginalCechWindow K ⊤ s.val) := by
  obtain ⟨a, ha, _⟩ := nativeD5OriginalCechDegreeZeroWindow_oldChart K s
  let P := nativeD5OriginalCechTopSingletonNamedSpec K a
  letI : IsOpenImmersion P.incl := P.isOpen
  have hW : P.incl.opensRange = nativeD5OriginalCechWindow K ⊤ s.val :=
    (nativeD5OriginalCechTopSingletonNamedSpec_range K a).trans
      ((congrArg (nativeD5OriginalCechWindow K ⊤) ha).symm)
  exact hW ▸ isAffineOpen_opensRange P.incl

theorem nativeD5OriginalOldSameUEnd_namedSingletonStacksInput
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n)))
    (s : Intersection 6 0) :
    let W := nativeD5OriginalCechWindow K ⊤ s.val
    IsAffineOpen W ∧ ∃ a : Fin 6, s.val = {a} ∧
      let P := nativeD5OriginalCechTopSingletonNamedSpec K a
      letI : IsOpenImmersion P.incl := P.isOpen
      P.incl.opensRange = W ∧
        ∀ f : P.A, NativeActualModuleLocalizes P.incl.opensRange
          (nativeActualChartBasicOpen P.incl f) (nativeActualChartBasicOpen_le P.incl f)
          (nativeActualMeetEndModuleSheaf (nativeD5OriginalChosenBundleOnLiteralSix K U))
          (Submonoid.powers ((nativeActualChartRingIso P.incl).inv f)) := by
  intro W
  obtain ⟨a, ha, _⟩ := nativeD5OriginalCechDegreeZeroWindow_oldChart K s
  let P := nativeD5OriginalCechTopSingletonNamedSpec K a
  letI : IsOpenImmersion P.incl := P.isOpen
  have hW : P.incl.opensRange = W :=
    (nativeD5OriginalCechTopSingletonNamedSpec_range K a).trans
      ((congrArg (nativeD5OriginalCechWindow K ⊤) ha).symm)
  exact ⟨nativeD5OriginalCechDegreeZeroWindow_isAffine K s, a, ha, hW,
    nativeD5OriginalOldSameUEnd_singletonPrincipalLocalizes K U localRetracts a⟩

#print axioms nativeD5OriginalCechDegreeZeroWindow_isAffine
#print axioms nativeD5OriginalOldSameUEnd_namedSingletonStacksInput
end HigherReconstruction.D5ActualAffine
end
