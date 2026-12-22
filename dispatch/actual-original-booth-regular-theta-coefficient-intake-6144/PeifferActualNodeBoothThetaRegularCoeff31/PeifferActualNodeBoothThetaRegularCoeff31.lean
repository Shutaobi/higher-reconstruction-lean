import HigherReconstruction.PeifferActualNodeBoothRegularCutAlg31
import HigherReconstruction.PeifferActualNodeBoothCutThetaSplit31

/-! The original coefficients act by the actual Θ on the same regular
right-e column. All algebraic equations are at the closed cochains,
before classes or any Booth comparison. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

open Characteristic.K.HExt.Polar.BRTV
open SYStalk.OmegaCup31 FiniteQuotient.Standard PointRecovery.Morita
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

private def actualNodeBoothColumnTheta31 (f : ActualNodeBoothColumnEnd31 k) :
    (actualNodeBoothSYTable31 k).ZMap (actualNodeBoothRegularColumnStalk31 k) (actualNodeBoothRegularColumnStalk31 k) 0 :=
  actualSYCoherentCycle31 k (A:=actualNodeBoothRegularColumnCoh31 k) (B:=actualNodeBoothRegularColumnCoh31 k) f

def actualNodeBoothRegularThetaCoeff31 (a : ActualNodeBoothLambda31 k) :
    (actualNodeBoothSYTable31 k).ZMap (actualNodeBoothRegularColumnStalk31 k) (actualNodeBoothRegularColumnStalk31 k) 0 :=
  actualNodeBoothColumnTheta31 k (actualNodeBoothRegularCutAlg31 k a)

theorem actualNodeBoothRegularThetaCoeff_e31 :
    actualNodeBoothRegularThetaCoeff31 k ((C (ground k).R (ground k).G).data k).e =
      actualNodeBoothCutThetaE31 k := rfl

theorem actualNodeBoothRegularThetaCoeff_zero31 :
    (actualNodeBoothRegularThetaCoeff31 k 0).val = 0 := by
  have p := congrArg (fun x : ActualNodeBoothColumnEnd31 k => (actualNodeBoothColumnTheta31 k x).val)
    (map_zero (actualNodeBoothRegularCutAlg31 k))
  exact p.trans (congrArg Subtype.val (actualSYCoherentCycle_zero31 k
    (A:=actualNodeBoothRegularColumnCoh31 k) (B:=actualNodeBoothRegularColumnCoh31 k)))

theorem actualNodeBoothRegularThetaCoeff_add31 (a b : ActualNodeBoothLambda31 k) :
    (actualNodeBoothRegularThetaCoeff31 k (a+b)).val =
      (actualNodeBoothRegularThetaCoeff31 k a).val + (actualNodeBoothRegularThetaCoeff31 k b).val := by
  let F := actualNodeBoothRegularCutAlg31 k
  have p := congrArg (fun x : ActualNodeBoothColumnEnd31 k => (actualNodeBoothColumnTheta31 k x).val)
    (map_add F a b)
  exact p.trans (congrArg Subtype.val (actualSYCoherentCycle_add31 k
    (A:=actualNodeBoothRegularColumnCoh31 k) (B:=actualNodeBoothRegularColumnCoh31 k) (F a) (F b)))

theorem actualNodeBoothRegularThetaCoeff_smul31 (r : k) (a : ActualNodeBoothLambda31 k) :
    (actualNodeBoothRegularThetaCoeff31 k (r • a)).val = r • (actualNodeBoothRegularThetaCoeff31 k a).val := by
  have p := congrArg (fun x : ActualNodeBoothColumnEnd31 k => (actualNodeBoothColumnTheta31 k x).val)
    (actualNodeBoothRegularCut_kSmul31 k r a)
  exact p.trans (congrArg Subtype.val (actualSYCoherentCycle_scalar31 k
    (A:=actualNodeBoothRegularColumnCoh31 k) (B:=actualNodeBoothRegularColumnCoh31 k) r
    (actualNodeBoothCutRegular31 k a)))

theorem actualNodeBoothRegularThetaCoeff_one31 :
    (actualNodeBoothRegularThetaCoeff31 k 1).val =
      (actualNodeBoothSYTable31 k).id (actualNodeBoothRegularColumnStalk31 k) := by
  have p := congrArg (fun x : ActualNodeBoothColumnEnd31 k => (actualNodeBoothColumnTheta31 k x).val)
    (map_one (actualNodeBoothRegularCutAlg31 k))
  exact p.trans (actualSYCoherentCycle_id_val31 k (actualNodeBoothRegularColumnCoh31 k))

theorem actualNodeBoothRegularThetaCoeff_mul31 (a b : ActualNodeBoothLambda31 k) :
    (actualNodeBoothRegularThetaCoeff31 k (a*b)).val =
      (actualNodeBoothSYTable31 k).m (rfl : (0:ℤ)+0=0)
        (actualNodeBoothRegularThetaCoeff31 k a).val (actualNodeBoothRegularThetaCoeff31 k b).val := by
  let F := actualNodeBoothRegularCutAlg31 k
  let X := actualNodeBoothRegularColumnCoh31 k
  have p := congrArg (fun x : ActualNodeBoothColumnEnd31 k => (actualNodeBoothColumnTheta31 k x).val)
    (map_mul F a b)
  exact p.trans (actualSYCoherentCycle_comp_val31 k (A:=X) (B:=X) (C:=X) (F b) (F a)).symm

#print axioms actualNodeBoothRegularThetaCoeff_e31
#print axioms actualNodeBoothRegularThetaCoeff_zero31
#print axioms actualNodeBoothRegularThetaCoeff_add31
#print axioms actualNodeBoothRegularThetaCoeff_smul31
#print axioms actualNodeBoothRegularThetaCoeff_one31
#print axioms actualNodeBoothRegularThetaCoeff_mul31
end HigherReconstruction.ResidueDual.Node
