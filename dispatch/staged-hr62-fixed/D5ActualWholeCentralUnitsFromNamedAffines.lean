import D5ActualWholeCentralOriginalAffineWindows
import D5ActualRelativeAffineStacks01I9Applicability
import D5ActualWholeCentralSameOriginalCech

/-! The Stack affine QC base-change theorem is used only for the
given geometric relative section units on actual inverse affine
opens. The individual per-face IsBaseChange hypotheses are now
derived on the actual old, arc/completed and two whole-central
paths, rather than supplied as local certificates. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}

def nativeD5WholeCentralUnitsOfNamedAffinePullbacks
    (A : NativeActualStacks01SDAffineBaseChange)
    (η₀ : NativeActualRelativeSectionUnit (independentOldZeroCartanToOld K) U U₀)
    (η'₀ : NativeActualRelativeSectionUnit (publishedWholeCentralToOldZero K c i hi) U₀ V₀)
    (ηt : NativeActualRelativeSectionUnit
      (publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi) U T)
    (η't : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T Vt)
    (h₀ : NativeActualStacks01I9ForChosenUnit η₀) (h'₀ : NativeActualStacks01I9ForChosenUnit η'₀)
    (ht : NativeActualStacks01I9ForChosenUnit ηt) (h't : NativeActualStacks01I9ForChosenUnit η't) :
    NativeD5WholeCentralSameOriginalUnits K c i hi (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt) where
  oldZero := η₀
  zeroToCentral := η'₀
  oldToCompleted := ηt
  completedToCentral := η't
  oldZero_affine s hs := h₀.affineBaseChange _ (nativeD5IndependentOldFiniteSpec K s hs)
    (nativeD5OldZeroInverseFiniteSpec K A s hs)
  zeroToCentral_affine s hs := h'₀.affineBaseChange _ (nativeD5OldZeroInverseFiniteSpec K A s hs)
    (nativeD5WholeCentralViaOldZeroFiniteSpec K c i hi A s hs)
  oldToCompleted_affine s hs := ht.affineBaseChange _ (nativeD5IndependentOldFiniteSpec K s hs)
    (nativeD5CompletedInverseOriginalFiniteSpec K c i hi A s hs)
  completedToCentral_affine s hs := h't.affineBaseChange _ (nativeD5CompletedInverseOriginalFiniteSpec K c i hi A s hs)
    (nativeD5WholeCentralViaTimeFiniteSpec K c i hi A s hs)

#print axioms nativeD5WholeCentralUnitsOfNamedAffinePullbacks
end HigherReconstruction.D5ActualAffine
end
