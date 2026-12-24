import HigherReconstruction.PaperJoins.Sec081ActualGammaAndDualReflexiveFromOwnEndSelfDualFreeColumn
import HigherReconstruction.PaperJoins.Sec081ActualCentralGammaEndBijectiveFromOwnEndReflexivity
import HigherReconstruction.PaperJoins.Sec081ActualZeroCartanEndSelfDualReflexiveFromNamedCrepantGD
import HigherReconstruction.PaperJoins.Sec081ActualZeroCartanOppositeMarkedDictionaryOwnGamma

/-! The exact old U's zero-Cartan pullback V₀ and its own actually marked free
projector now provide the three central section comparison ports from the
same proper crepant GD; no new central bundle / perverse generator choice. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open HROriginalKMCompletedNoetherianInput
open Moment.Transfer.GeometryMap.Reduction
universe u
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000

variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
variable (f₀ : ∀ a,NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (Kar : NativeActualOriginalKarMarkedChoice U)
local notation "R" => centralRing K
local notation "aC" => nativeD5PublishedCentralGamma K c i hi

include P Kar in
theorem originalActualZeroCartanOwnGammaInputsFromSameNamedGD81
    (tag0316 : AdicCompletionNoetherian0316.{u})
    (finiteEnd : letI := nativeActualGlobalEndBaseAlgebra aC V₀; Module.Finite R (End V₀))
    (zeroGD : NativeD5PublishedCentralTraceZeroGD81 K c i hi V₀ f₀) :
    letI := nativeActualGlobalEndBaseAlgebra aC V₀
    letI := nativeActualGlobalSectionBaseModule aC V₀
    Module.IsReflexive R (NativeActualGlobalSections V₀) ∧
    Module.IsReflexive R (Module.Dual R (NativeActualGlobalSections V₀)) ∧
    Function.Bijective (nativeActualGlobalEndPush aC V₀) := by
  letI := nativeActualGlobalEndBaseAlgebra aC V₀
  letI := nativeActualGlobalSectionBaseModule aC V₀
  let η := nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral
  let j := η.pulledUnitInclusion Kar.unit
  obtain ⟨p,split,_⟩ := P.originalZeroCartanActualFreeSplitReadsSameMark81 f₀ Kar
  let e := nativeD5PublishedCentralActualEndSelfDualOfGD81 K c i hi V₀ f₀ zeroGD
  have rr := nativeActualGammaAndDualReflexiveOfOwnSplitSelfDualEnd81 aC j p split finiteEnd e
  have r := nativeD5PublishedCentralActualEndReflexiveOfGD81 K c i hi V₀ f₀ finiteEnd zeroGD
  have q := originalActualCentralGammaEndBijectiveFromOwnEndReflexive81 K c i hi tag0316 V₀ f₀ j p split finiteEnd r
  exact ⟨rr.1,rr.2,q⟩

#print axioms originalActualZeroCartanOwnGammaInputsFromSameNamedGD81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
