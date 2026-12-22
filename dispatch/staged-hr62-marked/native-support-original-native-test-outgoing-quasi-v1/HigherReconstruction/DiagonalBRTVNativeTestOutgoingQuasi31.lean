import HigherReconstruction.DiagonalBRTVNativeTestOutgoingLiftCorrection31
import HigherReconstruction.DiagonalBRTVNativeTestOutgoingDetect31
import HigherReconstruction.DiagonalBRTVNativeTestResidualPrimitives31

/-! The actual outgoing comparison of the same native representable
Test is quasi. The lift is evaluation on the exact chosen identity
lift and the boundary comes from the actual two residual primitives. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalWeights
open DiagonalClasses (cycles)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z : S} (c : L.Test X Y Z) (W : S)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualNativeTestOutgoing_lift31 (hc : c.represents) (p : ℤ)
    (a : (actualNativeOutgoingPair31 (Table.pre W c.f)).X (p+1))
    (ha : (actualNativeOutgoingPair31 (Table.pre W c.f)).d (p+1) a=0) :
    ∃ z : (L.hom Z W).X (p+1+1), (L.hom Z W).d (p+1+1) z=0 ∧
      ∃ b : (actualNativeOutgoingPair31 (Table.pre W c.f)).X p,
        (actualNativeTestOutgoingCheck31 c W).app (p+1) z +
          (actualNativeOutgoingPair31 (Table.pre W c.f)).d p b = a := by
  let x := actualNativeTest_chooseIdConeLift31 c hc
  let a' : cycles (actualNativeOutgoingPair31 (Table.pre W c.f)) (p+1) := ⟨a,ha⟩
  obtain ⟨s,hs,t,ht⟩ := actualNativeTestResidual_primitives31 c hc x
  let z := actualNativeTestOutgoingEval31 c W (add_zero (p+1+1)) a x.x.val
  have hz : (L.hom Z W).d (p+1+1) z=0 :=
    actualNativeTestOutgoingEval_closed31 c W (add_zero (p+1+1)) a' x.x
  let s' := actualNativeTestOutgoingEval31 c W (show p+1+1+(-1)=p+1 by omega) a s
  let t' := actualNativeTestOutgoingEval31 c W (show p+1+1+(-2)=p by omega) a t
  exact ⟨z,hz,(twist (p+1+1) s',twist (p+1+1) t'),
    actualNativeTestOutgoing_liftCorrection31 c W p a' x s t hs ht⟩

theorem actualNativeTestOutgoing_quasi31 (hc : c.represents) :
    Quasi (actualNativeTestOutgoingCheck31 c W) where
  detect p z hz h := actualNativeTestOutgoing_detect31 c W hc p z hz h
  lift p y hy := actualNativeTestOutgoing_lift31 c W hc p y hy

#print axioms actualNativeTestOutgoing_lift31
#print axioms actualNativeTestOutgoing_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
