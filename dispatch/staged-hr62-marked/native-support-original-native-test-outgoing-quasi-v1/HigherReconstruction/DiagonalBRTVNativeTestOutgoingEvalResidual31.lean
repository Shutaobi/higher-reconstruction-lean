import HigherReconstruction.DiagonalBRTVNativeTestOutgoingEvalComposition31
import HigherReconstruction.DiagonalBRTVNativeTestResidualData31

/-! Exact evaluation of the original residuals in both out-going
components, comparing the original outgoing pair with the image of
its actual evaluation on the selected identity cone lift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalWeights
open DiagonalClasses (cycles)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z U : S} (c : L.Test X Y Z) (W : S)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualNativeTestOutgoingEval_YGen31 (p : ℤ)
    (a : (actualNativeOutgoingPair31 (Table.pre W c.f)).X p) :
    actualNativeTestOutgoingEval31 c W (add_zero (p+1)) a (actualNativeTestConeYGen31 c) = a.1 := by
  change L.m (add_zero (p+1)) a.1 (L.id Y) +
    L.m (show p+(0+1)=p+1 by omega) a.2 0 = a.1
  rw [map_zero,add_zero,(L.unit a.1).2]

theorem actualNativeTestOutgoingEval_XGen31 (p : ℤ)
    (a : (actualNativeOutgoingPair31 (Table.pre W c.f)).X p) :
    actualNativeTestOutgoingEval31 c W (show p+1+(-1)=p by omega) a (actualNativeTestConeXGen31 c) = a.2 := by
  change L.m (show p+1+(-1)=p by omega) a.1 0 + L.m (add_zero p) a.2 (L.id X) = a.2
  rw [map_zero,zero_add,(L.unit a.2).2]

theorem actualNativeTestOutgoingEval_YResidual31 (p : ℤ) (x : NativeTestIdConeLift31 c)
    (a : (actualNativeOutgoingPair31 (Table.pre W c.f)).X p) :
    actualNativeTestOutgoingEval31 c W (add_zero (p+1)) a (actualNativeTestResidualY31 c x) =
      a.1-((actualNativeTestOutgoingCheck31 c W).app p
        (actualNativeTestOutgoingEval31 c W (add_zero (p+1)) a x.x.val)).1 := by
  rw [actualNativeTestResidualY31,map_sub,actualNativeTestOutgoingEval_YGen31]
  have h := actualNativeTestOutgoingEval_pre31 c W (zero_add 0) (add_zero (p+1))
    (add_zero (p+1)) (add_zero (p+1)) a x.x.val c.i.val
  exact congrArg (fun y : (L.hom Y W).X (p+1) => a.1-y) h

theorem actualNativeTestOutgoingEval_XResidual31 (p : ℤ) (x : NativeTestIdConeLift31 c)
    (a : (actualNativeOutgoingPair31 (Table.pre W c.f)).X p) :
    actualNativeTestOutgoingEval31 c W (show p+1+(-1)=p by omega) a (actualNativeTestResidualX31 c x) =
      a.2-((actualNativeTestOutgoingCheck31 c W).app p
        (actualNativeTestOutgoingEval31 c W (add_zero (p+1)) a x.x.val)).2 := by
  rw [actualNativeTestResidualX31,map_sub,actualNativeTestOutgoingEval_XGen31]
  let e : p+1+(-1)=p := by omega
  have h := actualNativeTestOutgoingEval_pre31 c W (zero_add (-1)) e
    (add_zero (p+1)) e a x.x.val c.h
  exact congrArg (fun y : (L.hom X W).X p => a.2-y) h

#print axioms actualNativeTestOutgoingEval_YGen31
#print axioms actualNativeTestOutgoingEval_XGen31
#print axioms actualNativeTestOutgoingEval_YResidual31
#print axioms actualNativeTestOutgoingEval_XResidual31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
