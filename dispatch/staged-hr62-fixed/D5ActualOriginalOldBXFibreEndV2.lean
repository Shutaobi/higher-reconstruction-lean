import D5ActualOriginalOldBXFieldSectionScalar
import D5ActualGlobalEndAlgebraScalar
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Evaluate the actual endomorphisms of the supplied original U
on its genuine affine BX sections, and extend these SAME maps to
the field selected by the original Wire lift. This constructs
the action, rather than postulating a representation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {F : Type u} [Field F] (f : HROriginalWireBase.Surface K →+* F) (hf : Function.Injective f)

abbrev NativeD5OriginalOldBXSectionRing : Type u :=
  (independentOldRawScheme K).presheaf.obj (op (nativeD5OriginalOldBXWindow K))

abbrev NativeD5OriginalOldBXSections (U : (independentOldRawScheme K).Modules) : Type u :=
  chartSections (nativeD5OriginalOldBXWindow K) U

def nativeD5OriginalOldBXFibreEnd (U : (independentOldRawScheme K).Modules) :
    letI : Algebra (NativeD5OriginalOldBXSectionRing K) F :=
      (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
    End U →+* Module.End F
      (F ⊗[NativeD5OriginalOldBXSectionRing K] NativeD5OriginalOldBXSections K U) := by
  letI : Algebra (NativeD5OriginalOldBXSectionRing K) F :=
    (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5OriginalOldBXGlobalCartan K) U
  letI := nativeActualEndOnOpenBaseAlgebra (nativeD5OriginalOldBXGlobalCartan K)
    (nativeD5OriginalOldBXWindow K) U
  let ev := nativeActualGlobalEnd_evalAlg (nativeD5OriginalOldBXGlobalCartan K)
    (nativeD5OriginalOldBXWindow K) U
  exact (Module.End.baseChangeHom (NativeD5OriginalOldBXSectionRing K) F
    (NativeD5OriginalOldBXSections K U)).toRingHom.comp ev.toRingHom

theorem nativeD5OriginalOldBXFibreEnd_tmul
    (U : (independentOldRawScheme K).Modules) (a : End U)
    (r : F) (x : NativeD5OriginalOldBXSections K U) :
    letI : Algebra (NativeD5OriginalOldBXSectionRing K) F :=
      (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
    nativeD5OriginalOldBXFibreEnd K f hf U a (r ⊗ₜ[NativeD5OriginalOldBXSectionRing K] x) =
      r ⊗ₜ[NativeD5OriginalOldBXSectionRing K] (evalLinear (nativeD5OriginalOldBXWindow K) U a x) :=
  rfl

#print axioms nativeD5OriginalOldBXFibreEnd
#print axioms nativeD5OriginalOldBXFibreEnd_tmul
end HigherReconstruction.D5ActualAffine
end
