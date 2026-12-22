import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawClassMapAt31
import HigherReconstruction.DiagonalBRTVTableHomLiftDirectClass31

/-! Read the two stages of the actual original lifted functor map at
one fixed pair of underlying labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31
universe u
variable {k I : Type u} [Field k] {F : P k I}
local notation "L" => actualKoszulCohsTable31 F

def nativeAllKoszulLiftedRawMapAt31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (liftTable (L)).Hom A B 0 :=
  let X : Table.OriginalHZeroObj31 (L) := ⟨A⟩
  let Y : Table.OriginalHZeroObj31 (L) := ⟨B⟩
  let z : X ⟶ Y := nativeAllKoszulRawMapAt31 (A:=A) (B:=B) f
  (liftTableHZeroUp31 (L)).map (X:=X) (Y:=Y) z

theorem nativeAllKoszulLiftedRawMapAt_read31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    nativeAllKoszulLiftedRawMapAt31 (A:=A) (B:=B) f =
      liftHZeroValue31 (L) (A:=A) (B:=B) (nativeAllKoszulRawMapAt31 (A:=A) (B:=B) f) := rfl

#print axioms nativeAllKoszulLiftedRawMapAt31
#print axioms nativeAllKoszulLiftedRawMapAt_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
