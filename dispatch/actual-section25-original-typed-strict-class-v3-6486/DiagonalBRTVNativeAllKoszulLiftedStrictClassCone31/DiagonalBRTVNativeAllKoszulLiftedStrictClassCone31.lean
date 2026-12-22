import HigherReconstruction.DiagonalBRTVTableHomLiftRawClassCone31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulConeMatrix31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroIngressFac31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawClassMapAt31

/-! Anchor both wrapped endpoints before selecting the actual lifted
strict class. Its represented label is the same signed native cone and
its Test is the Hom lift of the original strict Test. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (liftTable liftHZero_comp_coneOverClass31)
universe u
variable {k I : Type u} [Field k] {F : P k I}
local notation "L₀" => actualKoszulCohsTable31 F
local notation "L₁" => liftTable (actualKoszulCohsTable31 F)
set_option maxRecDepth 4700

abbrev nativeAllKoszulLiftedStrictClassForCone31
    {A B : KoszulBounded31 F} (f : A ⟶ B) : (L₁).Hom A B 0 :=
  (nativeAllKoszulFullRawLiftedHZero31 F).map f

theorem nativeAllKoszulLiftedStrictClass_representsCone31
    {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (L₁).ConeOverClass31 (X:=A) (Y:=B)
      (nativeAllKoszulLiftedStrictClassForCone31 f) (nativeKoszulCone31 f) := by
  let S := nativeAllKoszulFullRawHZero31 F
  let c : (L₀).Test A B (nativeKoszulCone31 f) := nativeAllKoszulConeTest31 f
  have e : c.f = nativeAllKoszulSourceStrictCycle31 f := nativeAllKoszulConeTest_f31 f
  let atZero : (L₀).ZMap A B 0 → (L₀).Hom A B 0 := fun z => Table.degreeZero z
  have h₀ : atZero c.f = atZero (nativeAllKoszulSourceStrictCycle31 f) :=
    congrArg atZero e
  have h₁ : nativeAllKoszulRawMapAt31 (A:=A) (B:=B) f =
      atZero (nativeAllKoszulSourceStrictCycle31 f) :=
    nativeAllKoszulRawMapAt_read31 (A:=A) (B:=B) f
  have h : atZero c.f = nativeAllKoszulRawMapAt31 (A:=A) (B:=B) f :=
    h₀.trans h₁.symm
  have c₀ : (L₀).ConeOverClass31 (X:=A) (Y:=B) (S.map f) (nativeKoszulCone31 f) := by
    change (L₀).ConeOverClass31 (X:=A) (Y:=B)
      (nativeAllKoszulRawMapAt31 (A:=A) (B:=B) f) (nativeKoszulCone31 f)
    exact ⟨c, h, nativeAllKoszulConeRepresents31 f⟩
  exact liftHZero_comp_coneOverClass31 (T:=L₀) S f c₀

#print axioms nativeAllKoszulLiftedStrictClassForCone31
#print axioms nativeAllKoszulLiftedStrictClass_representsCone31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
