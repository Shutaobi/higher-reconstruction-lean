import D5ActualOriginalOldSameUVdBFiniteEvalDegreeOne
import D5ActualOriginalOldSameUFunctionalDualSpanTransport
import D5ActualOriginalOldSameUOrderedSourceOne
import D5ActualOriginalEndSheafTopPositiveCoh

/-! The degree-one VdB calculation with the originally chosen old
U and its one finite family of global functionals. The named
ordinary inputs concern old U itself and the actual evaluation
kernel, not cohomology of End(T₀). -/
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

local instance : CommRing (chartRing (⊤ : (literalSixChartScheme K).Opens)) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op (⊤ : (literalSixChartScheme K).Opens)) : Type u) from inferInstance

theorem nativeD5OriginalOldSameUVdBFiniteEval_degreeOneCohomology
    (p : Fin r → (U ⟶ nativeStructureModule (independentOldRawScheme K)))
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (W : (independentOldRawScheme K).Opens) (_ : x ∈ W) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U W (Fin n)))
    (oldSpans : ∀ s : Intersection 6 1,
      let W := nativeD5OriginalOldSameUOldWindow K (nativeD5OriginalCechWindow K ⊤ s.val)
      ∀ l : chartSections W U →ₗ[chartRing W] chartRing W,
        ∃ a : Fin r → chartRing W, ∀ x : chartSections W U,
          l x = ∑ i, a i * nativeActualFunctionalAt W (p i) x)
    (oldOne : ∀ z : NativeD5OriginalOldSameUOrderedSlots K U 1,
      nativeD5OriginalOldSameUOrderedDifferential K U 1 z = 0 →
        ∃ b : NativeD5OriginalOldSameUOrderedSlots K U 0,
          nativeD5OriginalOldSameUOrderedDifferential K U 0 b = z)
    (kernelTwo :
      let Q := kernel (nativeActualFunctionalFiniteEvaluation
        (fun i => nativeD5OriginalOldSameUTransportedProjection K (p i)))
      ∀ z : NativeD5OriginalCechSectionSlots K Q ⊤ 2,
        nativeD5OriginalCechSectionDifferential K Q ⊤ 2 z = 0 →
          ∃ b : NativeD5OriginalCechSectionSlots K Q ⊤ 1,
            nativeD5OriginalCechSectionDifferential K Q ⊤ 1 b = z) :
    Subsingleton (nativeD5OriginalEndSheafTopPositiveCoh K T₀ 0) := by
  let p₀ (i : Fin r) : T₀ ⟶ nativeStructureModule (literalSixChartScheme K) :=
    nativeD5OriginalOldSameUTransportedProjection K (p i)
  have span (s : Intersection 6 1) :
      let W := nativeD5OriginalCechWindow K ⊤ s.val
      ∀ l : chartSections W T₀ →ₗ[chartRing W] chartRing W,
        ∃ a : Fin r → chartRing W, ∀ x : chartSections W T₀,
          l x = ∑ i, a i * nativeActualFunctionalAt W (p₀ i) x :=
    nativeD5OriginalOldSameUTransportedProjection_dualSpan K
      (nativeD5OriginalCechWindow K ⊤ s.val) p (oldSpans s)
  have exactOne : Function.Exact (nativeD5OriginalEndSheafTopDifferential K T₀ 0)
      (nativeD5OriginalEndSheafTopDifferential K T₀ 1) := by
    intro x
    constructor
    · intro hx
      exact nativeD5OriginalOldSameUVdBFiniteEval_degreeOne_primitive K U p₀ localRetracts span
        (nativeD5OriginalOldSameUOrdered_sourceOne_of_oldPrimitive K U oldOne) kernelTwo x hx
    · rintro ⟨y, rfl⟩
      exact DFunLike.congr_fun (nativeD5OriginalCechSectionDifferential_square K E₀ ⊤ 0) y
  exact vanishes exactOne

#print axioms nativeD5OriginalOldSameUVdBFiniteEval_degreeOneCohomology
end HigherReconstruction.D5ActualAffine
end
