import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeTest31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsConeSourceOutSigned31
import HigherReconstruction.DiagonalBRTVBoundedNativeConeSplit31
import HigherReconstruction.DiagonalBRTVMarkedSplitCone31

/-! The five verified native cone matrix identities survive in the true signed Cohs Hom spaces with identical projections. This supplies rather than assumes the representable test. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B)

def actualKoszulCohsProjectiveConeMatrix31 :
    Table.SplitConeMatrix31 (actualKoszulCohsProjectiveConeTest31 f) := by
  let Z := actualKoszulCohsProjectiveCone31 f
  let g : A.val ⟶ B.val := f
  let u := actualKoszulCohsConeNativeCycle31 g
  let i := actualKoszulCohsProjectiveConeIn31 f
  let h := actualKoszulCohsProjectiveConeH31 f
  let p : (actualCohsKLinearComplex31 Z.val B.val).X 0 :=
    ⟨actualKoszulCohsConeTargetOutRaw31 g,actualKoszulCohsConeTargetOut_mem31 g⟩
  let q : (actualCohsKLinearComplex31 Z.val A.val).X 1 :=
    ⟨actualKoszulCohsConeSourceOutRaw31 g,actualKoszulCohsConeSourceOut_mem31 g⟩
  refine ⟨p,q,?_,?_,?_,?_,?_⟩
  · apply Subtype.ext
    change (actualCohsTableComp31 (A:=B.val) (B:=Z.val) (C:=B.val) (zero_add (0:ℤ)) p i).val =
      idHom B.val.base
    rw [actualCohsTableComp_read31,actualRegrade_self31]
    exact NativeCone31.targetOut_targetIn u.val u.property
  · apply Subtype.ext
    change (actualCohsTableComp31 (A:=A.val) (B:=Z.val) (C:=B.val) (zero_add (-1:ℤ)) p h).val = 0
    rw [actualCohsTableComp_read31,actualRegrade_self31]
    exact NativeCone31.targetOut_sourceIn u.val u.property
  · apply Subtype.ext
    change (actualCohsTableComp31 (A:=B.val) (B:=Z.val) (C:=A.val) (add_zero (1:ℤ)) q i).val = 0
    rw [actualCohsTableComp_read31,actualRegrade_self31]
    exact NativeCone31.sourceOut_targetIn u.val u.property
  · apply Subtype.ext
    change (actualCohsTableComp31 (A:=A.val) (B:=Z.val) (C:=A.val)
      (show (1:ℤ)+(-1)=0 by decide) q h).val = idHom A.val.base
    rw [actualCohsTableComp_read31,actualRegrade_self31]
    exact NativeCone31.sourceOut_sourceIn u.val u.property
  · apply Subtype.ext
    change (actualCohsTableComp31 (A:=Z.val) (B:=B.val) (C:=Z.val) (zero_add (0:ℤ)) i p).val +
      (actualCohsTableComp31 (A:=Z.val) (B:=A.val) (C:=Z.val) (show (-1:ℤ)+1=0 by decide) h q).val =
        idHom Z.val.base
    simp only [actualCohsTableComp_read31,actualRegrade_self31]
    exact NativeCone31.targetIn_targetOut_add_sourceIn_sourceOut u.val u.property

theorem actualKoszulCohsProjectiveConeRepresents31 :
    (actualKoszulCohsProjectiveConeTest31 f).represents :=
  (actualKoszulCohsProjectiveConeMatrix31 f).represents

#print axioms actualKoszulCohsProjectiveConeMatrix31
#print axioms actualKoszulCohsProjectiveConeRepresents31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
