import HigherReconstruction.PaperJoins.Sec081ActualOppositeMarkedDictionaryOfOwnGamma
import HigherReconstruction.PaperJoins.Sec081ActualZeroCartanGammaNonprojectiveAndFreeRankOneOnSamePull

/-! The exact φ/free dictionary on the original central V₀ and its
own physical O-projector. Standard literature inputs are the natural
actual VdB End_X→End_R Γ isomorphism, structural scalar identification,
and reflexivity of the same section module and its dual. The output N
is the actual dual, not an independently chosen module or a supplied
marked isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc Moment.Transfer.GeometryMap.Reduction
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
variable (f₀ : ∀ a,NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (Kar : NativeActualOriginalKarMarkedChoice U)
local notation "Y" => publishedCompletedCentralSurface K c i hi
local notation "R" => centralRing K
local notation "aC" => nativeD5PublishedCentralGamma K c i hi

theorem originalZeroCartanOppositeMarkedDictionaryOfOwnGamma81
    (scalar : Function.Bijective aC)
    (reflect : letI := nativeActualGlobalSectionBaseModule aC V₀
      Module.IsReflexive R (NativeActualGlobalSections V₀))
    (dualReflect : letI := nativeActualGlobalSectionBaseModule aC V₀
      Module.IsReflexive R (Module.Dual R (NativeActualGlobalSections V₀)))
    (qΓ : Function.Bijective (nativeActualGlobalEndPush aC V₀)) :
    letI := nativeActualGlobalSectionBaseModule aC V₀
    letI := nativeActualGlobalEndBaseAlgebra aC V₀
    let N := Module.Dual R (NativeActualGlobalSections V₀)
    Module.IsReflexive R N ∧
      ∃ (l : N→ₗ[R]R) (v : N) (φ : End V₀≃ₐ[R](Module.End R N)ᵐᵒᵖ),
        l v=1 ∧ φ (P.actualCentralOrigZeroMark f₀ Kar.unit Kar.projection)=
          MulOpposite.op (originalMarkedRankOneOp81 l v) := by
  letI := nativeActualGlobalSectionBaseModule aC V₀
  letI := nativeActualGlobalEndBaseAlgebra aC V₀
  let η := nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral
  let j := η.pulledUnitInclusion Kar.unit
  obtain ⟨p,split,mark⟩ := P.originalZeroCartanActualFreeSplitReadsSameMark81 f₀ Kar
  obtain ⟨l,v,φ,lv,free⟩ := originalActualOppositeMarkedDictionaryOfOwnGamma81
    aC j p split scalar reflect qΓ
  exact ⟨dualReflect,l,v,φ,lv,(congrArg φ mark.symm).trans free⟩

#print axioms originalZeroCartanOppositeMarkedDictionaryOfOwnGamma81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
