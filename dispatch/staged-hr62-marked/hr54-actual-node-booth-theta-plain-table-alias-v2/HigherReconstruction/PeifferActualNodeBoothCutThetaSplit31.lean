import HigherReconstruction.PeifferActualNodeBoothCutStalkSplit31
import HigherReconstruction.DiagonalBRTVActualSYCoherentCycleStrict31

/-! The actual Θ of the split maps in the full singular Yoneda table.
These are equalities of the original closed cochains, not their classes. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

open Characteristic.K.HExt.Polar.BRTV
open SYStalk.OmegaCup31 PointRecovery.Morita FiniteQuotient.Standard
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

abbrev actualNodeBoothSYTable31 := actualSYTable31 k (R:=(ground k).R)

def actualNodeBoothCutThetaIncl31 :
    (actualNodeBoothSYTable31 k).ZMap (actualNodeBoothRightECutStalk31 k) (actualNodeBoothRegularColumnStalk31 k) 0 :=
  actualSYCoherentCycle31 k (A:=actualNodeBoothRightECutCoh31 k)
    (B:=actualNodeBoothRegularColumnCoh31 k) (actualNodeBoothRightECutIncl31 k)

def actualNodeBoothCutThetaProj31 :
    (actualNodeBoothSYTable31 k).ZMap (actualNodeBoothRegularColumnStalk31 k) (actualNodeBoothRightECutStalk31 k) 0 :=
  actualSYCoherentCycle31 k (A:=actualNodeBoothRegularColumnCoh31 k)
    (B:=actualNodeBoothRightECutCoh31 k) (actualNodeBoothRightECutProj31 k)

def actualNodeBoothCutThetaE31 :
    (actualNodeBoothSYTable31 k).ZMap (actualNodeBoothRegularColumnStalk31 k) (actualNodeBoothRegularColumnStalk31 k) 0 :=
  actualSYCoherentCycle31 k (A:=actualNodeBoothRegularColumnCoh31 k)
    (B:=actualNodeBoothRegularColumnCoh31 k)
    (actualNodeBoothCutRegular31 k ((C (ground k).R (ground k).G).data k).e)

theorem actualNodeBoothCutTheta_pi31 :
    (actualNodeBoothSYTable31 k).m (rfl : (0:ℤ)+0=0) (actualNodeBoothCutThetaProj31 k).val (actualNodeBoothCutThetaIncl31 k).val =
      (actualNodeBoothSYTable31 k).id (actualNodeBoothRightECutStalk31 k) := by
  let A := actualNodeBoothRightECutCoh31 k
  let B := actualNodeBoothRegularColumnCoh31 k
  have q := actualSYCoherentCycle_comp_val31 k (A:=A) (B:=B) (C:=A)
    (actualNodeBoothRightECutIncl31 k) (actualNodeBoothRightECutProj31 k)
  have p := congrArg (fun t : A.M →ₗ[(ground k).R] A.M =>
    (actualSYCoherentCycle31 k (A:=A) (B:=A) t).val) (actualNodeBoothCutSplit_pi31 k)
  exact (q.trans p).trans (actualSYCoherentCycle_id_val31 k A)

theorem actualNodeBoothCutTheta_ip31 :
    (actualNodeBoothSYTable31 k).m (rfl : (0:ℤ)+0=0) (actualNodeBoothCutThetaIncl31 k).val (actualNodeBoothCutThetaProj31 k).val =
      (actualNodeBoothCutThetaE31 k).val := by
  let A := actualNodeBoothRightECutCoh31 k
  let B := actualNodeBoothRegularColumnCoh31 k
  have q := actualSYCoherentCycle_comp_val31 k (A:=B) (B:=A) (C:=B)
    (actualNodeBoothRightECutProj31 k) (actualNodeBoothRightECutIncl31 k)
  have p := congrArg (fun t : B.M →ₗ[(ground k).R] B.M =>
    (actualSYCoherentCycle31 k (A:=B) (B:=B) t).val) (actualNodeBoothCutSplit_ip31 k)
  exact q.trans p

#print axioms actualNodeBoothCutTheta_pi31
#print axioms actualNodeBoothCutTheta_ip31
end HigherReconstruction.ResidueDual.Node
