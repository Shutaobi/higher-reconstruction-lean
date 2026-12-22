import HigherReconstruction.HHBarCharPathAdapter
import HigherReconstruction.HHBarCharLemma23
import HigherReconstruction.HHBarCharPolyProduct

/-!
Identify the two-object formulas of the prism proof with the actual
reduced matrix hom spaces and their polynomial differentials. In our
ordering, the destination of each arrow is on the left.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

open BarTriangular BarCoderivation BarDesuspension HHBarMap
namespace MatrixBar


open DiagonalBar (Test Grade θ theta_grade bd twist_as_sign)
variable [CharZero k] (ad : Adapted T b)

open DiagonalBar.Prism
variable {u : End k I} (hu : u ∈ Point.E (omitted0 k T) 3) (hd : wt 1 u)
set_option maxHeartbeats 1400000

omit [CharZero k] in
omit [Fintype I] [DecidableEq I] in
theorem cube_central {m : ℕ} (h : u ∈ Point.E (omitted0 k T) m) :
    u ∈ central k T := by
  induction h using Submodule.span_induction with
  | mem a h =>
    obtain ⟨w,hw,rfl⟩ := h
    clear hw
    induction w with
    | nil => rw [Point.mono_nil]; exact one_mem _
    | cons i w ih =>
      rw [Point.mono_cons]
      exact mul_mem (central_take i.val i.property) ih
  | zero => exact zero_mem _
  | add _ _ _ _ h l => exact (central k T).add_mem h l
  | smul r a _ h => exact (central k T).smul_mem h r

def twistOdd : Odd (source ad) :=
  Odd.ofStrict (x:=centralLetter (p:=0) (cube_central hu) hd)
    (sectionCycle ad (p:=0) (cube_central hu) hd).property

theorem twistCycle : (twistOdd ad hu hd).cycle =
    sectionCycle ad (p:=0) (cube_central hu) hd := rfl

theorem twistMatrix : decode k T (twistOdd ad hu hd).x = (deform ad hu hd).W.op :=
  decode_center (p:=0) (cube_central hu) hd

omit [CharZero k] in
theorem decode_theta {v : L k T} (hv : Grade g (p-1) v) :
    decode k T (θ g 1 v) = CompletedDiagonalOperators.parity (decode k T v) := by
  have e : decode k T v ∈ good k T p := decode_degree _ (by
    intro i hi
    have h := hv i hi
    unfold g at h
    omega)
  rw [theta_grade _ hv,sub_add_cancel,one_mul,map_smul,parity_twist p _ e.1,twist_as_sign (k:=k)]

theorem differential (i j : Bool) (t : k) {v : L k T} (hv : Grade g (p-1) v) :
    (deform ad hu hd).df (time i t) (time j t) (decode k T v) =
      decode k T ((source ad).d v + t • (twistOdd ad hu hd).shear j i v) := by
  rw [Omission.formula,map_add,map_smul,Odd.shear,map_sub]
  change _ = decode k T (deriv ad v) +
    t • (decode k T (product k T ((twistOdd ad hu hd).active j) v) -
      decode k T (product k T (θ g 1 v) ((twistOdd ad hu hd).active i)))
  rw [decode_d,decode_mul,decode_mul,decode_theta hv,← coeff_smul,← coeff_smul]
  cases i <;> cases j <;>
    simp [Odd.active,time,twistMatrix,sub_eq_add_neg,add_assoc]

theorem polynomial_differential (i j : Bool) (v : ((deform ad hu hd).reducedP i j).X p) (t : k) :
    (((deform ad hu hd).reducedP i j).d p v).val t =
      decode k T ((source ad).d ((frame ad).encode p ⟨v.val t,v.property.2 t⟩) +
        t • (twistOdd ad hu hd).shear j i ((frame ad).encode p ⟨v.val t,v.property.2 t⟩)) := by
  rw [← differential ad hu hd i j t ((frame ad).grade _),frame_decode]
  rfl

#print axioms cube_central
#print axioms twistOdd
#print axioms differential
#print axioms polynomial_differential
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
