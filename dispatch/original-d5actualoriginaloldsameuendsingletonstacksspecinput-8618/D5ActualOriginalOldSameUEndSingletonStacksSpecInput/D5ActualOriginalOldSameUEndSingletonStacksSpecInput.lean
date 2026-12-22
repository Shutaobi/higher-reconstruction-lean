import D5ActualOriginalOldSameUSingletonPrincipalQC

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

theorem nativeD5OriginalOldSameUEnd_namedSingletonStacksSpecInput
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n)))
    (s : Intersection 6 0) :
    let W := nativeD5OriginalCechWindow K ⊤ s.val
    ∃ a : Fin 6, s.val = {a} ∧ Nonempty (NativeActualSpecOpenPresentation W) ∧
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
  have hSpec : Nonempty (NativeActualSpecOpenPresentation W) :=
    ⟨⟨P.A, P.incl, P.isOpen, P.range.trans
      (congrArg (fun V : (literalSixChartScheme K).Opens => V.carrier)
        (congrArg (nativeD5OriginalCechWindow K ⊤) ha)).symm⟩⟩
  exact ⟨a, ha, hSpec, hW,
    nativeD5OriginalOldSameUEnd_singletonPrincipalLocalizes K U localRetracts a⟩

#print axioms nativeD5OriginalOldSameUEnd_namedSingletonStacksSpecInput
end HigherReconstruction.D5ActualAffine
end
