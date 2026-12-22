import HigherReconstruction.PeifferBoothNativeRightCutExact31

/-! The same fixed-e elements, once with the canonical restriction of
scalars, once with the previously supplied compatible R-tower. Compare
them by the identity linear equivalence, not by equating instances. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
universe u

variable {T G : Type u} [CommRing T] [AddCommGroup G] [Module T G]
  (C : Corner T G)

def nativeRightCutSameFixed31 (X : Type u) [AddCommGroup X]
    [Module T X] [Module (Module.End T G)ᵐᵒᵖ X]
    [IsScalarTower T (Module.End T G)ᵐᵒᵖ X] :
    C.NativeRightCut31 X ≃ₗ[T] ↥(C.cutE X) where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' t x := by
    apply Subtype.ext
    change algebraMap T ((Module.End T G)ᵐᵒᵖ) t • x.val = t • x.val
    exact IsScalarTower.algebraMap_smul (Module.End T G)ᵐᵒᵖ t x.val

variable {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] [Module T X] [Module T Y]
  [Module (Module.End T G)ᵐᵒᵖ X] [Module (Module.End T G)ᵐᵒᵖ Y]
  [IsScalarTower T (Module.End T G)ᵐᵒᵖ X] [IsScalarTower T (Module.End T G)ᵐᵒᵖ Y]

theorem nativeRightCutSameFixed_val31 (x : C.NativeRightCut31 X) :
    (C.nativeRightCutSameFixed31 X x).val = x.val := rfl

theorem nativeRightCutSameFixed_natural31 (f : X →ₗ[(Module.End T G)ᵐᵒᵖ] Y) :
    (C.nativeRightCutSameFixed31 Y).toLinearMap.comp (C.nativeRightCutMap31 f) =
      (C.cutMap f).comp (C.nativeRightCutSameFixed31 X).toLinearMap :=
  LinearMap.ext (fun _ => Subtype.ext rfl)

#print axioms nativeRightCutSameFixed31
#print axioms nativeRightCutSameFixed_val31
#print axioms nativeRightCutSameFixed_natural31
end HigherReconstruction.FiniteQuotient.Corner
