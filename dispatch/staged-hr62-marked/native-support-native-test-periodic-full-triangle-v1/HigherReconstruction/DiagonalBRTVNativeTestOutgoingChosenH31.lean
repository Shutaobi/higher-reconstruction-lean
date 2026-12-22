import HigherReconstruction.DiagonalBRTVNativeTestOutgoingQuasi31
import HigherReconstruction.DiagonalBRTVNativeOutgoingHProj31

/-! The exact outgoing cohomology identification, with its chosen
preimage induced by evaluation on the very same identity lift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalWeights
open DiagonalClasses (H cycles cls exacts onH onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z : S} (c : L.Test X Y Z) (W : S)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def actualNativeTestOutgoingHRead31 (hc : c.represents) (p : ℤ) :
    L.Hom Z W (p+1) ≃ₗ[k] H (actualNativeOutgoingPair31 (Table.pre W c.f)) p :=
  (actualNativeStepGradeH31 (L.hom Z W) p).symm.trans
    (DiagonalClasses.iso (actualNativeTestOutgoingCheck31 c W) (actualNativeTestOutgoing_quasi31 c W hc) p)

theorem actualNativeTestOutgoingHRead_cls31 (hc : c.represents) (p : ℤ)
    (z : cycles (L.hom Z W) (p+1)) :
    actualNativeTestOutgoingHRead31 c W hc p (cls (L.hom Z W) (p+1) z) =
      cls (actualNativeOutgoingPair31 (Table.pre W c.f)) p
        (DiagonalClasses.onCycles (actualNativeTestOutgoingCheck31 c W) p z) := by
  let e := DiagonalClasses.iso (actualNativeTestOutgoingCheck31 c W)
    (actualNativeTestOutgoing_quasi31 c W hc) p
  calc
    _ = e (cls (actualNativeStepGradeCochain31 (L.hom Z W)) p z) := by
      change e ((actualNativeStepGradeH31 (L.hom Z W) p).symm (cls (L.hom Z W) (p+1) z)) = _
      rw [← actualNativeStepGradeH_cls31 (L.hom Z W) p z,LinearEquiv.symm_apply_apply]
    _ = _ := DiagonalClasses.iso_cls (actualNativeTestOutgoingCheck31 c W)
      (actualNativeTestOutgoing_quasi31 c W hc) z

def actualNativeTestOutgoing_evalChosenCycle31 (hc : c.represents) (p : ℤ)
    (a : cycles (actualNativeOutgoingPair31 (Table.pre W c.f)) p) :
    cycles (L.hom Z W) (p+1) :=
  let x := actualNativeTest_chooseIdConeLift31 c hc
  ⟨actualNativeTestOutgoingEval31 c W (add_zero (p+1)) a.val x.x.val,
    actualNativeTestOutgoingEval_closed31 c W (add_zero (p+1)) a x.x⟩

theorem actualNativeTestOutgoing_checkEvalChosen31 (hc : c.represents) (q : ℤ)
    (a : cycles (actualNativeOutgoingPair31 (Table.pre W c.f)) q) :
    onH (actualNativeTestOutgoingCheck31 c W) q
      (cls (actualNativeStepGradeCochain31 (L.hom Z W)) q
        (actualNativeTestOutgoing_evalChosenCycle31 c W hc q a)) =
      cls (actualNativeOutgoingPair31 (Table.pre W c.f)) q a := by
  obtain ⟨p,rfl⟩ : ∃ p : ℤ, p+1=q := ⟨q-1,by omega⟩
  let x := actualNativeTest_chooseIdConeLift31 c hc
  obtain ⟨s,hs,t,ht⟩ := actualNativeTestResidual_primitives31 c hc x
  let s' := actualNativeTestOutgoingEval31 c W (show p+1+1+(-1)=p+1 by omega) a.val s
  let t' := actualNativeTestOutgoingEval31 c W (show p+1+1+(-2)=p by omega) a.val t
  exact actualNativeQuasiLift_classReadAt31 (actualNativeTestOutgoingCheck31 c W) (n:=p) rfl
    (actualNativeTestOutgoing_evalChosenCycle31 c W hc (p+1) a) a
    (twist (p+1+1) s',twist (p+1+1) t')
    (actualNativeTestOutgoing_liftCorrection31 c W p a x s t hs ht)

#print axioms actualNativeTestOutgoingHRead31
#print axioms actualNativeTestOutgoingHRead_cls31
#print axioms actualNativeTestOutgoing_evalChosenCycle31
#print axioms actualNativeTestOutgoing_checkEvalChosen31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
