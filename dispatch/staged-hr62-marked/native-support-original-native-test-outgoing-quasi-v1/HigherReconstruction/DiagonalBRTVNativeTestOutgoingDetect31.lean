import HigherReconstruction.DiagonalBRTVNativeTestOutgoingEvalBoundary31
import HigherReconstruction.DiagonalBRTVNativeTestOutgoingEvalComposition31
import HigherReconstruction.DiagonalBRTVNativeTestConnectingClass31

/-! Boundary detection for the actual outgoing check. Evaluate the
given boundary on the selected identity cone lift, then add the
actual original b-correction with the correct parity. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalWeights
open DiagonalClasses (cycles)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z : S} (c : L.Test X Y Z) (W : S)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualNativeTestOutgoing_detect31 (hc : c.represents) (p : ℤ)
    (z : (L.hom Z W).X (p+1+1)) (hz : (L.hom Z W).d (p+1+1) z=0)
    (h : ∃ a : (actualNativeOutgoingPair31 (Table.pre W c.f)).X p,
      (actualNativeOutgoingPair31 (Table.pre W c.f)).d p a =
        (actualNativeTestOutgoingCheck31 c W).app (p+1) z) :
    ∃ b : (L.hom Z W).X (p+1), (L.hom Z W).d (p+1) b = z := by
  obtain ⟨a,ha⟩ := h
  let x := actualNativeTest_chooseIdConeLift31 c hc
  let z₀ : L.ZMap Z W (p+1+1) := ⟨z,hz⟩
  let e : (p+1+1)+(-1)=p+1 := by omega
  let y : (L.hom Z W).X (p+1) := actualNativeTestOutgoingEval31 c W (add_zero (p+1)) a x.x.val
  let b := twist (p+1+1) (L.m e z x.b)
  let db₀ : (L.hom Z Z).X 0 := cast (congrArg (L.hom Z Z).X (show (-1:ℤ)+1=0 by decide))
    ((L.hom Z Z).d (-1) x.b)
  have hy : (L.hom Z W).d (p+1) y =
      L.m (add_zero (p+1+1)) z ((c.check Z).app 0 x.x.val) := by
    have hh := actualNativeTestOutgoingEval_leftD31 c W (add_zero (p+1)) a x.x
    rw [ha,actualNativeTestOutgoingEval_check31] at hh
    exact hh
  have hdb : (L.hom Z W).d (p+1) b =
      L.m (add_zero (p+1+1)) z db₀ :=
    (actualNativeClosedLeftDTransportAt31 e (show (-1:ℤ)+1=0 by decide)
      (add_zero (p+1+1)) rfl z₀ x.b).symm
  have h₀ : (c.check Z).app 0 x.x.val+db₀ = L.id Z := x.eq
  refine ⟨y+b,?_⟩
  calc
    _ = L.m (add_zero (p+1+1)) z ((c.check Z).app 0 x.x.val+(L.hom Z Z).d (-1) x.b) := by
      rw [map_add,hy,hdb,map_add]
    _ = z := by rw [h₀,(L.unit z).2]

#print axioms actualNativeTestOutgoing_detect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
