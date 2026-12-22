import HigherReconstruction.PeifferBoothNativeRightCutExact31

/-! A finite native right module is finite after restriction along the
canonical base map: restrict its own finite free cover. Its original
right-e cut is a quotient under the existing idempotent projector. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
universe u

variable (T G X : Type u) [CommRing T] [AddCommGroup G] [Module T G] [AddCommGroup X]
    [Module (Module.End T G)ᵐᵒᵖ X]
    [Module.Finite T (Module.End T G)ᵐᵒᵖ] [Module.Finite (Module.End T G)ᵐᵒᵖ X]

theorem nativeRightBase_finite31 :
    letI := nativeRightBase31 T G X
    Module.Finite T X := by
  letI := nativeRightBase31 T G X
  letI := nativeRightBase_tower31 T G X
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (Module.End T G)ᵐᵒᵖ X
  letI : Module.Finite T (Fin n → (Module.End T G)ᵐᵒᵖ) := inferInstance
  exact Module.Finite.of_surjective (f.restrictScalars T) hf

variable {T G} (C : Corner T G)

theorem nativeRightCut_finite31 : Module.Finite T (C.NativeRightCut31 X) := by
  letI := nativeRightBase31 T G X
  letI := nativeRightBase_tower31 T G X
  letI : Module.Finite T X := nativeRightBase_finite31 T G X
  change Module.Finite T ↥(C.cutE X)
  exact Module.Finite.of_surjective (C.project (X := X))
    (fun y => ⟨y.val, C.project_retract y⟩)

#print axioms nativeRightBase_finite31
#print axioms nativeRightCut_finite31
end HigherReconstruction.FiniteQuotient.Corner
