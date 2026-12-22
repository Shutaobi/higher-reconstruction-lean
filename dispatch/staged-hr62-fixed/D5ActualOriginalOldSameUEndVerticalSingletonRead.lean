import D5ActualOriginalCechTopSingletonNamedChart
import D5ActualModuleInjectiveCokernelColumn
import D5ActualModuleSectionsVerticalCohOne
import D5ActualNamedOldClosureIndependentCartan

/-! Transport the same evaluated column along actual equalities of
the old singleton opens. The cohomology quotient is not replaced,
and zero on the affine charts is an explicit input, not inferred. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas

universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

local notation "E₀" => nativeActualMeetEndModuleSheaf
  ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)
variable (P : NativeActualModuleInjectiveCokernelColumn E₀)

theorem nativeD5OriginalOldSameUEnd_singletonVerticalCohOne_typeEq (a : Fin 6) :
    let A := nativeD5OriginalCechTopSingletonNamedSpec K a
    letI : IsOpenImmersion A.incl := A.isOpen
    NativeActualModuleSectionsVerticalCohOne
        (op (nativeD5OriginalCechWindow K ⊤ {a})) P.d₀ P.d₁ P.d₀_comp_d₁_zero =
      NativeActualModuleSectionsVerticalCohOne
        (op A.incl.opensRange) P.d₀ P.d₁ P.d₀_comp_d₁_zero :=
  congrArg (fun W : (literalSixChartScheme K).Opens =>
    NativeActualModuleSectionsVerticalCohOne (op W) P.d₀ P.d₁ P.d₀_comp_d₁_zero)
    (nativeD5OriginalCechTopSingletonNamedSpec_range K a).symm

theorem nativeD5OriginalOldSameUEnd_allWindowVerticalAcyclic_of_oldCharts
    (zeroOnCharts : ∀ a : Fin 6,
      Subsingleton (NativeActualModuleSectionsVerticalCohOne
        (op (nativeD5OriginalSixOrderedAtlas K a)) P.d₀ P.d₁ P.d₀_comp_d₁_zero)) :
    ∀ s : Intersection 6 0,
      Subsingleton (NativeActualModuleSectionsVerticalCohOne
        (op (nativeD5OriginalCechWindow K ⊤ s.val)) P.d₀ P.d₁ P.d₀_comp_d₁_zero) := by
  intro s
  obtain ⟨a, _, hW⟩ := nativeD5OriginalCechDegreeZeroWindow_oldChart K s
  exact (congrArg (fun W : (literalSixChartScheme K).Opens =>
    Subsingleton (NativeActualModuleSectionsVerticalCohOne (op W) P.d₀ P.d₁ P.d₀_comp_d₁_zero))
    hW.symm).mp (zeroOnCharts a)

#print axioms nativeD5OriginalOldSameUEnd_singletonVerticalCohOne_typeEq
#print axioms nativeD5OriginalOldSameUEnd_allWindowVerticalAcyclic_of_oldCharts
end HigherReconstruction.D5ActualAffine
end
