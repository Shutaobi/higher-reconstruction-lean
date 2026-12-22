import HigherReconstruction.DiagonalBRTVActualKoszulCohsConeSourceInSigned31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryIngress31
import HigherReconstruction.DiagonalBRTVTest

/-! The verified signed native cone columns in the full bounded
strict K dg table, without a termwise-projective label restriction.
This is the original native cone, not a chosen quasi-equivalent one. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F} (f : A ⟶ B)

def nativeAllKoszulConeIn31 :
    ((actualKoszulCohsTable31 F).hom B (nativeKoszulCone31 f)).X 0 :=
  ⟨actualKoszulCohsConeTargetInRaw31 f,actualKoszulCohsConeTargetIn_mem31 f⟩

def nativeAllKoszulConeH31 :
    ((actualKoszulCohsTable31 F).hom A (nativeKoszulCone31 f)).X (-1) :=
  ⟨actualKoszulCohsConeSourceInRaw31 f,actualKoszulCohsConeSourceIn_mem31 f⟩

def nativeAllKoszulConeTest31 :
    (actualKoszulCohsTable31 F).Test A B (nativeKoszulCone31 f) where
  f := nativeAllKoszulSourceStrictCycle31 f
  i := ⟨nativeAllKoszulConeIn31 f,Subtype.ext
    (NativeCone31.targetIn_closed (actualKoszulCohsConeNativeCycle31 f).val
      (actualKoszulCohsConeNativeCycle31 f).property)⟩
  h := nativeAllKoszulConeH31 f
  dh := by
    apply Subtype.ext
    change delta (-1) (nativeAllKoszulConeH31 f).val =
      (actualCohsTableComp31 (A:=A) (B:=B) (C:=nativeKoszulCone31 f)
        (zero_add (0:ℤ)) (nativeAllKoszulConeIn31 f)
        (nativeAllKoszulSourceStrictCycle31 f).val).val
    rw [actualCohsTableComp_read31,actualRegrade_self31]
    exact NativeCone31.sourceIn_delta (actualKoszulCohsConeNativeCycle31 f).val
      (actualKoszulCohsConeNativeCycle31 f).property

theorem nativeAllKoszulConeTest_f31 :
    (nativeAllKoszulConeTest31 f).f = nativeAllKoszulSourceStrictCycle31 f := rfl

#print axioms nativeAllKoszulConeIn31
#print axioms nativeAllKoszulConeH31
#print axioms nativeAllKoszulConeTest31
#print axioms nativeAllKoszulConeTest_f31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
