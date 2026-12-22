import HigherReconstruction.DiagonalBRTVNativeSizedRightAllTable31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! The genuine H⁰ functor from a literal family of right modules
to all right modules.  It is full and faithful coefficientwise. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory DiagonalRight NativeSizedDGRight31
universe u t
variable {k : Type u} [Field k] {Q : Source.{u,u+1,u+1} k} {T : Type t}
variable (real : T → ModuleR Q)

abbrev NativeRightLiteralTable31 := (sizedRightAllTable31 Q).full real

def nativeRightFullHZeroIncl31 :
    OriginalHZeroObj31 (NativeRightLiteralTable31 real) ⥤
      OriginalHZeroObj31 (sizedRightAllTable31 Q) where
  obj A := ⟨real A.val⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance nativeRightFullHZeroIncl_full31 : (nativeRightFullHZeroIncl31 real).Full where
  map_surjective f := ⟨f,rfl⟩

instance nativeRightFullHZeroIncl_faithful31 : (nativeRightFullHZeroIncl31 real).Faithful where
  map_injective h := h

#print axioms nativeRightFullHZeroIncl31
#print axioms nativeRightFullHZeroIncl_full31
#print axioms nativeRightFullHZeroIncl_faithful31
end HigherReconstruction.PointRecovery.Morita.Table
end
