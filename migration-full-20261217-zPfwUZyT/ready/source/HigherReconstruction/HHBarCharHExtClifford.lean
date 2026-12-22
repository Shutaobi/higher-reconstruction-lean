import HigherReconstruction.HHBarCharHExtPiece
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

/-- The period in the exterior presentation. It is a coordinate and
will not be distinguished by our algebra invariants. -/
def period (k : Type*) [Field k] (d : ℤ) : Periodic k := AddMonoidAlgebra.single d 1

theorem periods (a b : ℤ) : period k a * period k b = period k (a+b) := by
  rw [period,period,AddMonoidAlgebra.single_mul_single,one_mul]
  rfl

theorem reg_sign (x : Exterior k I) :
    reg k I (KoszulWick.sign x) = parity (reg k I x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | ι_mul x v ih =>
    rw [map_mul,CliffordAlgebra.involute_ι,map_mul,map_neg,ih,map_mul,map_mul]
    have e : parity (reg k I (ExteriorAlgebra.ι (Periodic k) v)) =
        -reg k I (ExteriorAlgebra.ι (Periodic k) v) := by
      rw [reg,represent,ExteriorAlgebra.lift_ι_apply]
      exact parity_contract _
    rw [e]

theorem aug_sign (x : Exterior k I) : aug (KoszulWick.sign x) = aug x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | ι_mul x v ih =>
    rw [map_mul,CliffordAlgebra.involute_ι,map_mul,map_neg,aug_ι,neg_zero,zero_mul,
      map_mul,aug_ι,zero_mul]

/-- The free rank-two extension x + yq of the entire exterior algebra,
with q²=u, qx=sign(x)q. This is not the ordinary Cartesian product ring. -/
def Clifford (k I : Type*) [Field k] := Exterior k I × Exterior k I

namespace Clifford
instance : AddCommGroup (Clifford k I) := inferInstanceAs (AddCommGroup (Exterior k I × Exterior k I))
def pair (x y : Exterior k I) : Clifford k I := (x,y)
def asPair (x : Clifford k I) : Exterior k I × Exterior k I := x
def fst (x : Clifford k I) := x.asPair.1
def snd (x : Clifford k I) := x.asPair.2
@[ext] theorem ext {x y : Clifford k I} (h : x.fst=y.fst) (t : x.snd=y.snd) : x=y :=
  Prod.ext h t
instance : One (Clifford k I) := ⟨pair 1 0⟩
instance : Mul (Clifford k I) where
  mul f g := pair (f.fst*g.fst + period k 1 • (f.snd * KoszulWick.sign g.snd))
    (f.fst*g.snd + f.snd * KoszulWick.sign g.fst)

@[simp] theorem fst_pair (x y : Exterior k I) : (pair x y).fst = x := rfl
@[simp] theorem snd_pair (x y : Exterior k I) : (pair x y).snd = y := rfl
@[simp] theorem fst_add (x y : Clifford k I) : (x+y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : Clifford k I) : (x+y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_one : (1:Clifford k I).fst = 1 := rfl
@[simp] theorem snd_one : (1:Clifford k I).snd = 0 := rfl
@[simp] theorem fst_zero : (0:Clifford k I).fst = 0 := rfl
@[simp] theorem snd_zero : (0:Clifford k I).snd = 0 := rfl
theorem fst_mul (x y : Clifford k I) :
    (x*y).fst = x.fst*y.fst + period k 1 • (x.snd * KoszulWick.sign y.snd) := rfl
theorem snd_mul (x y : Clifford k I) :
    (x*y).snd = x.fst*y.snd + x.snd * KoszulWick.sign y.fst := rfl

theorem double_sign (x : Exterior k I) :
    KoszulWick.sign (KoszulWick.sign x) = x := CliffordAlgebra.involute_involute _

instance : Ring (Clifford k I) where
  mul_assoc x y z := by
    apply ext <;> simp only [fst_mul,snd_mul,map_add,map_mul,map_smul,double_sign,add_mul,
      mul_add,smul_add,smul_mul_assoc,mul_smul_comm,mul_assoc] <;> abel
  one_mul x := by apply ext <;> simp [fst_mul,snd_mul]
  mul_one x := by apply ext <;> simp [fst_mul,snd_mul]
  zero_mul x := by apply ext <;> simp [fst_mul,snd_mul]
  mul_zero x := by apply ext <;> simp [fst_mul,snd_mul]
  left_distrib x y z := by
    apply ext <;> simp only [fst_mul,snd_mul,fst_add,snd_add,map_add,mul_add,smul_add] <;> abel
  right_distrib x y z := by
    apply ext <;> simp only [fst_mul,snd_mul,fst_add,snd_add,add_mul,smul_add] <;> abel

#print axioms reg_sign
#print axioms aug_sign
end Clifford
end HExt
end HigherReconstruction.Characteristic.K
