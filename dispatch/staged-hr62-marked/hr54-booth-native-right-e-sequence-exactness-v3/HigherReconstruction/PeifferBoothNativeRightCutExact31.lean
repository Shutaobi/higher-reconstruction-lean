import HigherReconstruction.PeifferExactCorner
import Mathlib.Algebra.Exact

/-! Apply the old exact corner to genuinely native right End-modules.
Their T-action is prescribed by the original algebraMap, not supplied
as a separate restriction-of-scalars choice. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
universe u

variable (T G : Type u) [CommRing T] [AddCommGroup G] [Module T G]

def nativeRightBase31 (X : Type u) [AddCommGroup X]
    [Module (Module.End T G)ᵐᵒᵖ X] : Module T X :=
  Module.compHom X (algebraMap T (Module.End T G)ᵐᵒᵖ)

theorem nativeRightBase_tower31 (X : Type u) [AddCommGroup X]
    [Module (Module.End T G)ᵐᵒᵖ X] :
    letI := nativeRightBase31 T G X
    IsScalarTower T (Module.End T G)ᵐᵒᵖ X := by
  letI := nativeRightBase31 T G X
  exact IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

variable {T G} (C : Corner T G)

def nativeRightCutSubmodule31 (X : Type u) [AddCommGroup X]
    [Module (Module.End T G)ᵐᵒᵖ X] :
    letI := nativeRightBase31 T G X
    Submodule T X := by
  letI := nativeRightBase31 T G X
  letI := nativeRightBase_tower31 T G X
  exact C.cutE X

abbrev NativeRightCut31 (X : Type u) [AddCommGroup X]
    [Module (Module.End T G)ᵐᵒᵖ X] :=
  ↥(C.nativeRightCutSubmodule31 X)

variable {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module (Module.End T G)ᵐᵒᵖ X] [Module (Module.End T G)ᵐᵒᵖ Y]
  [Module (Module.End T G)ᵐᵒᵖ Z]

def nativeRightCutMap31 (f : X →ₗ[(Module.End T G)ᵐᵒᵖ] Y) :
    C.NativeRightCut31 X →ₗ[T] C.NativeRightCut31 Y := by
  letI := nativeRightBase31 T G X
  letI := nativeRightBase31 T G Y
  letI := nativeRightBase_tower31 T G X
  letI := nativeRightBase_tower31 T G Y
  exact C.cutMap f

theorem nativeRightCutMap_val31 (f : X →ₗ[(Module.End T G)ᵐᵒᵖ] Y)
    (x : C.NativeRightCut31 X) : (C.nativeRightCutMap31 f x).val = f x.val := rfl

theorem nativeRightCut_exact31
    (f : X →ₗ[(Module.End T G)ᵐᵒᵖ] Y)
    (g : Y →ₗ[(Module.End T G)ᵐᵒᵖ] Z) (hfg : Function.Exact f g) :
    Function.Exact (C.nativeRightCutMap31 f) (C.nativeRightCutMap31 g) := by
  letI := nativeRightBase31 T G X
  letI := nativeRightBase31 T G Y
  letI := nativeRightBase31 T G Z
  letI := nativeRightBase_tower31 T G X
  letI := nativeRightBase_tower31 T G Y
  letI := nativeRightBase_tower31 T G Z
  change Function.Exact (C.cutMap f) (C.cutMap g)
  exact fun y => C.cut_exact (f := f) (g := g) hfg y

theorem nativeRightCut_shortExact31
    (f : X →ₗ[(Module.End T G)ᵐᵒᵖ] Y)
    (g : Y →ₗ[(Module.End T G)ᵐᵒᵖ] Z)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective (C.nativeRightCutMap31 f) ∧
      Function.Exact (C.nativeRightCutMap31 f) (C.nativeRightCutMap31 g) ∧
        Function.Surjective (C.nativeRightCutMap31 g) := by
  letI := nativeRightBase31 T G X
  letI := nativeRightBase31 T G Y
  letI := nativeRightBase31 T G Z
  letI := nativeRightBase_tower31 T G X
  letI := nativeRightBase_tower31 T G Y
  letI := nativeRightBase_tower31 T G Z
  change Function.Injective (C.cutMap f) ∧ Function.Exact (C.cutMap f) (C.cutMap g) ∧
    Function.Surjective (C.cutMap g)
  exact ⟨C.cut_inj hf, fun y => C.cut_exact (f := f) (g := g) hfg y, C.cut_onto hg⟩

#print axioms nativeRightBase_tower31
#print axioms nativeRightCutMap_val31
#print axioms nativeRightCut_exact31
#print axioms nativeRightCut_shortExact31
end HigherReconstruction.FiniteQuotient.Corner
