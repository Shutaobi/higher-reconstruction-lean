import HigherReconstruction.HHBarFoldLower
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


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
/-! Smith §2.3 places the variables on creation rather than annihilation.
We implement this change on actual finite exterior operators. For one
axis T=W−C has square −1; P=grading*T is an involution which exchanges
that coordinate and fixes every other creation/annihilation operator. -/
namespace AxisSwap
open HigherReconstruction.Characteristic.Point (negmul mulneg)
abbrev Wg (R : Type*) [CommRing R] (i : I) : DiagonalOrdinary.E R I :=
  wedge (R:=R) (Pi.single i (1:R))
abbrev Ct (R : Type*) [CommRing R] (i : I) : DiagonalOrdinary.E R I :=
  contract (R:=R) (V:=I → R) (LinearMap.proj i)
def blade (R : Type*) [CommRing R] (i : I) : DiagonalOrdinary.E R I :=
  Wg R i - Ct R i
def mirror (R : Type*) [CommRing R] (i : I) : DiagonalOrdinary.E R I :=
  grading * blade R i

theorem car (i j : I) :
    Ct R i * Wg R j + Wg R j * Ct R i = if i=j then 1 else 0 := by
  rw [Ct,Wg,basicCAR,LinearMap.proj_apply,CompletedDiagonalOperators.scalar]
  by_cases e : i=j
  · rw [if_pos e,e,Pi.single_eq_same,map_one]
  · rw [if_neg e,Pi.single_eq_of_ne e,map_zero]

theorem blade_sq (i : I) : blade R i * blade R i = -1 := by
  calc
    _ = Wg R i * Wg R i - (Ct R i * Wg R i + Wg R i * Ct R i) +
        Ct R i * Ct R i := by simp only [blade, sub_mul, mul_sub]; abel
    _ = _ := by rw [car,if_pos rfl,Wg,Ct,wedge_sq,contract_sq,zero_sub,add_zero]

theorem blade_odd (i : I) : parity (blade R i) = -blade R i := by
  rw [blade,map_sub,Wg,Ct,parity_wedge,parity_contract,neg_sub']

theorem mirror_sq (i : I) : mirror R i * mirror R i = 1 := by
  have t : grading * blade R i * grading = -blade R i := blade_odd i
  rw [mirror,← mul_assoc,t,negmul,blade_sq,neg_neg]

theorem mirror_odd (i : I) : parity (mirror R i) = -mirror R i := by
  have e : parity (R:=R) (V:=I → R) grading = grading := by
    change grading * grading * grading = _
    rw [grading_sq,one_mul]
  rw [mirror,map_mul,e,blade_odd,mulneg]

theorem mirror_relation {i : I} {x y : DiagonalOrdinary.E R I}
    (ey : parity y = -y) (e : blade R i * x + y * blade R i = 0) :
    mirror R i * x * mirror R i = y := by
  have h : grading * y = -(y * grading) := by
    have h' : grading * y * grading = -y := ey
    have eq : (grading * y * grading) * grading = (-y) * grading :=
      congrArg (fun a : DiagonalOrdinary.E R I => a * grading) h'
    rw [mul_assoc (grading * y),grading_sq,mul_one,negmul] at eq
    exact eq
  have u : mirror R i * x = y * mirror R i := by
    rw [mirror,mul_assoc,eq_neg_of_add_eq_zero_left e,mulneg,← mul_assoc,h,negmul,
      neg_neg,mul_assoc]
  rw [u,mul_assoc,mirror_sq,mul_one]

theorem mirror_wedge (i j : I) :
    mirror R i * Wg R j * mirror R i = if i=j then Ct R j else Wg R j := by
  split
  next e =>
    subst j
    apply mirror_relation (parity_contract _)
    change blade R i * Wg R i + Ct R i * blade R i = 0
    rw [blade,sub_mul,mul_sub,Wg,Ct,wedge_sq,contract_sq,sub_zero,zero_sub,neg_add_cancel]
  next e =>
    apply mirror_relation (parity_wedge _)
    calc
      _ = (Wg R i * Wg R j + Wg R j * Wg R i) -
          (Ct R i * Wg R j + Wg R j * Ct R i) := by simp only [blade, sub_mul, mul_sub]; abel
      _ = 0 := by rw [car,if_neg e,Wg,Wg,wedge_anticommutes,sub_zero]

theorem mirror_contract (i j : I) :
    mirror R i * Ct R j * mirror R i = if i=j then Wg R j else Ct R j := by
  split
  next e =>
    subst j
    apply mirror_relation (parity_wedge _)
    change blade R i * Ct R i + Wg R i * blade R i = 0
    rw [blade,sub_mul,mul_sub,Wg,Ct,wedge_sq,contract_sq,sub_zero,zero_sub,add_neg_cancel]
  next e =>
    apply mirror_relation (parity_contract _)
    calc
      _ = (Ct R j * Wg R i + Wg R i * Ct R j) -
          (Ct R i * Ct R j + Ct R j * Ct R i) := by simp only [blade, sub_mul, mul_sub]; abel
      _ = 0 := by rw [car,if_neg (Ne.symm e),Ct,Ct,contract_anticommutes,sub_zero]

#print axioms mirror_sq
#print axioms mirror_wedge
#print axioms mirror_contract
end AxisSwap
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
