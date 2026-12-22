import HigherReconstruction.DiagonalBRTVNativeAllKoszulConeTest31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsConeSourceOutSigned31
import HigherReconstruction.DiagonalBRTVBoundedNativeConeSplit31
import HigherReconstruction.DiagonalBRTVMarkedSplitCone31

/-! The five original cone-column identities on the actual full
bounded K table. The columns and split identities were already
verified without projectivity; only the label domain changes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F} (f : A ⟶ B)

def nativeAllKoszulConeMatrix31 :
    Table.SplitConeMatrix31 (nativeAllKoszulConeTest31 f) := by
  let Z := nativeKoszulCone31 f
  let u := actualKoszulCohsConeNativeCycle31 f
  let i := nativeAllKoszulConeIn31 f
  let h := nativeAllKoszulConeH31 f
  let p : (actualCohsKLinearComplex31 Z B).X 0 :=
    ⟨actualKoszulCohsConeTargetOutRaw31 f,actualKoszulCohsConeTargetOut_mem31 f⟩
  let q : (actualCohsKLinearComplex31 Z A).X 1 :=
    ⟨actualKoszulCohsConeSourceOutRaw31 f,actualKoszulCohsConeSourceOut_mem31 f⟩
  refine ⟨p,q,?_,?_,?_,?_,?_⟩
  · apply Subtype.ext
    change (actualCohsTableComp31 (A:=B) (B:=Z) (C:=B) (zero_add (0:ℤ)) p i).val =
      idHom B.base
    rw [actualCohsTableComp_read31,actualRegrade_self31]
    exact NativeCone31.targetOut_targetIn u.val u.property
  · apply Subtype.ext
    change (actualCohsTableComp31 (A:=A) (B:=Z) (C:=B) (zero_add (-1:ℤ)) p h).val = 0
    rw [actualCohsTableComp_read31,actualRegrade_self31]
    exact NativeCone31.targetOut_sourceIn u.val u.property
  · apply Subtype.ext
    change (actualCohsTableComp31 (A:=B) (B:=Z) (C:=A) (add_zero (1:ℤ)) q i).val = 0
    rw [actualCohsTableComp_read31,actualRegrade_self31]
    exact NativeCone31.sourceOut_targetIn u.val u.property
  · apply Subtype.ext
    change (actualCohsTableComp31 (A:=A) (B:=Z) (C:=A)
      (show (1:ℤ)+(-1)=0 by decide) q h).val = idHom A.base
    rw [actualCohsTableComp_read31,actualRegrade_self31]
    exact NativeCone31.sourceOut_sourceIn u.val u.property
  · apply Subtype.ext
    change (actualCohsTableComp31 (A:=Z) (B:=B) (C:=Z) (zero_add (0:ℤ)) i p).val +
      (actualCohsTableComp31 (A:=Z) (B:=A) (C:=Z) (show (-1:ℤ)+1=0 by decide) h q).val =
        idHom Z.base
    simp only [actualCohsTableComp_read31,actualRegrade_self31]
    exact NativeCone31.targetIn_targetOut_add_sourceIn_sourceOut u.val u.property

theorem nativeAllKoszulConeRepresents31 :
    (nativeAllKoszulConeTest31 f).represents :=
  (nativeAllKoszulConeMatrix31 f).represents

#print axioms nativeAllKoszulConeMatrix31
#print axioms nativeAllKoszulConeRepresents31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
