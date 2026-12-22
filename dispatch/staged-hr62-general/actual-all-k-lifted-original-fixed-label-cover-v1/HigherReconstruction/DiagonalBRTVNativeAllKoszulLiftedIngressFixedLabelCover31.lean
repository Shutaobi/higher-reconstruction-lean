import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroIngressFac31

/-! Exact object coverage of the original lifted raw H⁰ ingress:
the label is unchanged and merely wrapped in the lifted table. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open TableHomLift31 (liftTable)
universe u
variable {k I : Type u} [Field k]

theorem nativeAllKoszulFullRawLiftedHZero_obj_eq31 (F : P k I)
    (A : KoszulBounded31 F) :
    (nativeAllKoszulFullRawLiftedHZero31 F).obj A =
      (⟨A⟩ : Table.OriginalHZeroObj31 (liftTable (actualKoszulCohsTable31 F))) := rfl

theorem nativeAllKoszulFullRawLiftedHZero_obj_surjective31 (F : P k I) :
    Function.Surjective (nativeAllKoszulFullRawLiftedHZero31 F).obj := by
  rintro ⟨A⟩
  exact ⟨A, nativeAllKoszulFullRawLiftedHZero_obj_eq31 F A⟩

#print axioms nativeAllKoszulFullRawLiftedHZero_obj_eq31
#print axioms nativeAllKoszulFullRawLiftedHZero_obj_surjective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
