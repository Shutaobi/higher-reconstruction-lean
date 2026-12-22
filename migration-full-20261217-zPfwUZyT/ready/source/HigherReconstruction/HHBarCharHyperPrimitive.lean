import HigherReconstruction.HHBarCharHyperFrame
import HigherReconstruction.HHBarCharHyperCorner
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

namespace Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open DiagonalPowerBoxes PointRecovery ExteriorCoordinates

/-- Either the ordinary or the twisted matrix factorization. -/
structure Differential (F : P k I) where
  op : ordinary k I
  grade : wt 1 op
  square : op * op = CompletedDiagonalOperators.scalar (curvature F)

namespace Differential
def standard (hb : Splits F b) : Differential F :=
  ⟨D b,D_degree b,D_square b hb⟩

def changed [CharZero k] (hb : Splits F b) (M : Omission T b) (t : k) : Differential F :=
  ⟨M.W.T (parameter I t),M.W.T_grade _ (parameter_wt _), M.W.T_split hb _⟩

def object (d : Differential F) : Probe (R k I) (curvature F) where
  space := Space k I
  obj := {
    part := vectors (basis k I) (len I)
    D := d.op
    homogeneous := degree_on_vectors _ _ d.grade
    square x := (DFunLike.congr_fun d.square x).trans (scalar_apply _ _) }
  frame := {idx:=Leg I,b:=basis k I,w:=len I,grade:=fun _ => rfl}

theorem object_standard (hb : Splits F b) : object (standard hb) = point hb := rfl

end Differential

namespace Blocks
variable {y w : J → I} (B : Blocks T b y w)

variable [Fintype J] (d : Differential F)

def compressed : Module.End (Target k I) (Vec k w) :=
  B.compress.comp (d.op.comp (inflate k w))

theorem compress_grade (n : ℤ) (z : Space k I) (h : z ∈ vectors (basis k I) (len I) n) :
    B.compress z ∈ vectors (Pi.basisFun (Target k I) (Selected k w)) (fun i => len I i.val) n := by
  refine read_grade k w _ ?_
  have e := degree_on_vectors _ _ (B.good_project (fun _ => true)).1 n z h
  rwa [add_zero] at e

variable (c : d.op * B.p₀ = B.p₀ * d.op)
include c in
theorem apply_in (x : Vec k w) : inflate k w (B.compressed d x) = d.op (inflate k w x) := by
  change inflate k w (B.compress (d.op _)) = _
  rw [B.split_into,← Module.End.mul_apply,←c,Module.End.mul_apply,B.stable]

include c in
theorem apply_out (x : Space k I) : B.compressed d (B.compress x) = B.compress (d.op x) := by
  apply inflate_injective
  rw [B.apply_in d c,B.split_into,B.split_into,← Module.End.mul_apply,c,Module.End.mul_apply]

def splitProbe : Probe (R k I) (curvature F) where
  space := Vec k w
  obj := {
    part := vectors (Pi.basisFun (Target k I) (Selected k w)) (fun i => len I i.val)
    D := B.compressed d
    homogeneous := by
      intro n x h
      apply (inflate_grade k w _).mp
      rw [B.apply_in d c]
      exact degree_on_vectors _ _ d.grade n _ ((inflate_grade k w n).mpr h)
    square := by
      intro x
      apply inflate_injective
      rw [map_smul,B.apply_in d c,B.apply_in d c,← Module.End.mul_apply,d.square,scalar_apply] }
  frame := {idx:=Selected k w,b:=Pi.basisFun (Target k I) _,w:=fun i => len I i.val,grade:=fun _ => rfl}

theorem standard_comm (hb : Splits F b) :
    (Differential.standard hb).op * B.p₀ = B.p₀ * (Differential.standard hb).op := by
  have e := B.closed (fun _ => true)
  rw [delta_apply,parity_twist 0 _ (B.good_project _).1] at e
  exact sub_eq_zero.mp e

theorem changed_comm [CharZero k] (hb : Splits F b) (M : Omission T b) (t : k) :
    (Differential.changed hb M t).op * B.p₀ = B.p₀ * (Differential.changed hb M t).op := by
  change (D b + parameter I t • M.W.op)*B.p₀ = B.p₀*(D b + parameter I t • M.W.op)
  rw [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,show D b*B.p₀=B.p₀*D b from B.standard_comm hb,
    show M.W.op*B.p₀=B.p₀*M.W.op from B.fixed M _]

def primitive (hb : Splits F b) := B.splitProbe _ (B.standard_comm hb)
def primitiveTwist [CharZero k] (hb : Splits F b) (M : Omission T b) (t : k) :=
  B.splitProbe _ (B.changed_comm hb M t)

#print axioms primitive
#print axioms primitiveTwist
end Blocks


end Hyper
end Axis
end HigherReconstruction.Characteristic.K
