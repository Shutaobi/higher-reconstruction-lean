import D5ActualOriginalCechCokernelGlobalLiftFromBoundary
import D5ActualOriginalOldSameUEndWitnessFromLocalSections
import D5ActualOriginalOldSameUEndDegreeOneFromKarmazyn

/-! This is the original same-U degree-one reverse bridge: the
local quotient lifts on the original singleton windows and exactness
of the original signed row force a global lift in the literal
first cokernel. No comparison of derived categories is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas

universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

local notation "T₀" => (nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U
local notation "E₀" => nativeActualMeetEndModuleSheaf T₀
local notation "W₀" => (⊤ : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_globalQuotientSurj_of_degreeOneExact
    {I : (literalSixChartScheme K).Modules} (j : E₀ ⟶ I) [Mono j]
    (exact₁ : Function.Exact (nativeD5OriginalEndSheafTopDifferential K T₀ 0)
      (nativeD5OriginalEndSheafTopDifferential K T₀ 1))
    (localSurj : ∀ s : Intersection 6 0,
      let W := nativeD5OriginalCechWindow K W₀ s.val
      Function.Surjective (fun x : chartSections W I => (cokernel.π j).val.app (op W) x)) :
    Function.Surjective
      (fun x : chartSections W₀ I => (cokernel.π j).val.app (op W₀) x) := by
  intro z
  obtain ⟨b, c, hb, hc, closed⟩ :=
    nativeD5OriginalOldSameUEnd_closedWitness_of_localSections K U j z localSurj
  have closed' : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0 := closed
  obtain ⟨a, ha⟩ := (exact₁ c).mp closed'
  exact nativeD5OriginalCechCokernelGlobal_lift_of_boundary K W₀ j z b c a hb hc.symm ha

#print axioms nativeD5OriginalOldSameUEnd_globalQuotientSurj_of_degreeOneExact
end HigherReconstruction.D5ActualAffine
end
