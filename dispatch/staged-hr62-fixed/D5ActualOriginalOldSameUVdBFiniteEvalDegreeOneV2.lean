import D5ActualOriginalOldSameUVdBFiniteEvalPairSurjOfPointwiseFrames
import D5ActualOriginalCechDegreeOneKernelCycle
import D5ActualOriginalCechDegreeOneKernelCorrection
import D5ActualOriginalCechFiniteSourcePrimitives

/-! The finite evaluation chase on the same original End(T₀). The
input primitive assertions are only for T₀ in degree one and the
literal finite-evaluation kernel in degree two. No comparison with
derived sections or vanishing of End(T₀) is an input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {r : ℕ}
local notation "T₀" => nativeD5OriginalChosenBundleOnLiteralSix K U
local notation "E₀" => nativeActualMeetEndModuleSheaf T₀
local notation "B₀" => nativeActualFunctionalFiniteSource T₀ r

variable (p : Fin r → (T₀ ⟶ nativeStructureModule (literalSixChartScheme K)))
local notation "φ" => nativeActualFunctionalFiniteEvaluation p
local notation "Q₀" => kernel φ

theorem nativeD5OriginalOldSameUVdBFiniteEval_degreeOne_primitive
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n)))
    (spans : ∀ s : Intersection 6 1,
      let W := nativeD5OriginalCechWindow K ⊤ s.val
      ∀ l : chartSections W T₀ →ₗ[chartRing W] chartRing W,
        ∃ a : Fin r → chartRing W, ∀ x : chartSections W T₀,
          l x = ∑ i, a i * nativeActualFunctionalAt W (p i) x)
    (sourceOne : ∀ z : NativeD5OriginalCechSectionSlots K T₀ ⊤ 1,
      nativeD5OriginalCechSectionDifferential K T₀ ⊤ 1 z = 0 →
        ∃ a : NativeD5OriginalCechSectionSlots K T₀ ⊤ 0,
          nativeD5OriginalCechSectionDifferential K T₀ ⊤ 0 a = z)
    (kernelTwo : ∀ z : NativeD5OriginalCechSectionSlots K Q₀ ⊤ 2,
      nativeD5OriginalCechSectionDifferential K Q₀ ⊤ 2 z = 0 →
        ∃ a : NativeD5OriginalCechSectionSlots K Q₀ ⊤ 1,
          nativeD5OriginalCechSectionDifferential K Q₀ ⊤ 1 a = z)
    (c : NativeD5OriginalCechSectionSlots K E₀ ⊤ 1)
    (hc : nativeD5OriginalCechSectionDifferential K E₀ ⊤ 1 c = 0) :
    ∃ t : NativeD5OriginalCechSectionSlots K E₀ ⊤ 0,
      nativeD5OriginalCechSectionDifferential K E₀ ⊤ 0 t = c := by
  obtain ⟨b, hb⟩ := nativeD5OriginalOldSameUVdBFiniteEval_cochainOne_surjective_of_oldMeetRetracts
    K U p localRetracts spans c
  obtain ⟨z, hzb, hz⟩ := nativeD5OriginalCechCochain_degreeOneLift_kernelCycle K φ ⊤ b c hb hc
  obtain ⟨a, ha⟩ := kernelTwo z hz
  obtain ⟨b', hb', hclosed⟩ :=
    nativeD5OriginalCechCochain_degreeOneLift_correct K φ ⊤ b c hb a z hzb ha
  obtain ⟨b₀, hb₀⟩ := nativeD5OriginalCechFiniteSource_degreeOne_primitives K T₀ ⊤ r sourceOne b' hclosed
  refine ⟨nativeD5OriginalCechCochainsOnMorphism K φ ⊤ 0 b₀, ?_⟩
  calc
    _ = nativeD5OriginalCechCochainsOnMorphism K φ ⊤ 1
        (nativeD5OriginalCechSectionDifferential K B₀ ⊤ 0 b₀) :=
      (nativeD5OriginalCechCochainsOnMorphism_differential K φ ⊤ 0 b₀).symm
    _ = nativeD5OriginalCechCochainsOnMorphism K φ ⊤ 1 b' :=
      congrArg (fun x : NativeD5OriginalCechSectionSlots K B₀ ⊤ 1 =>
        nativeD5OriginalCechCochainsOnMorphism K φ ⊤ 1 x) hb₀
    _ = c := hb'

#print axioms nativeD5OriginalOldSameUVdBFiniteEval_degreeOne_primitive
end HigherReconstruction.D5ActualAffine
end
