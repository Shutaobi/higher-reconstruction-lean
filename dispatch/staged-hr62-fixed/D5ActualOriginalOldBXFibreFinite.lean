import D5ActualOriginalOldBXFibreEnd
import D5ActualAtlasFiniteIntersectionTFiniteProjective
import Mathlib.RingTheory.TensorProduct.Finite

/-! Finiteness on the true original BX chart follows from finite
local frames of the same supplied actual U, using the previously
checked principal-cover argument. In particular it is not an
assumption on the representation or its vertex dimensions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalOldGenericB
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] [CharZero K]
variable {F : Type u} [Field F] (f : HROriginalWireBase.Surface K →+* F) (hf : Function.Injective f)
local notation "Q" => NativeD5OriginalOldBXSectionRing

theorem nativeD5OriginalOldBXSections_finiteProjective (U : (independentOldRawScheme K).Modules)
    (point : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens)) :
    Module.Finite (Q K) (NativeD5OriginalOldBXSections K U) ∧
      Module.Projective (Q K) (NativeD5OriginalOldBXSections K U) := by
  letI : IsOpenImmersion (originalOldWireBXLiftIndependent K) :=
    originalOldWireBXLiftIndependent_isOpen K
  have h : NativeActualTPointwiseSplit U (nativeD5OriginalOldBXWindow K) :=
    point.onSubopen le_top
  exact nativeActualChart_finiteProjective_of_pointwiseActualFrames
    (originalOldWireBXLiftIndependent K) U h

theorem nativeD5OriginalOldBXFibre_finite (U : (independentOldRawScheme K).Modules)
    (point : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens)) :
    letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
    Module.Finite F (F ⊗[Q K] NativeD5OriginalOldBXSections K U) := by
  letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
  letI : Module.Finite (Q K) (NativeD5OriginalOldBXSections K U) :=
    (nativeD5OriginalOldBXSections_finiteProjective U point).1
  exact Module.Finite.base_change (Q K) F (NativeD5OriginalOldBXSections K U)

#print axioms nativeD5OriginalOldBXSections_finiteProjective
#print axioms nativeD5OriginalOldBXFibre_finite
end HigherReconstruction.D5ActualAffine
end
