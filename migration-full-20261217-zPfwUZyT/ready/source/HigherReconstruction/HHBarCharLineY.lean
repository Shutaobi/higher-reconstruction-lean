import HigherReconstruction.HHBarCharAgree
import HigherReconstruction.HHBarCharLinePoint

/-! The actual pair differential along a normal axis is exactly the
parameter times the contraction on the first leg. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalEnriched DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable [CharZero k] {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial


def dir (R : Type*) [CommRing R] : Option I → Ops R (I → R)
  | none => 0
  | some i => Residual.take R i

theorem point_restrict (hb : Clean T b) (i : Option I) (hi : freeAxis T i) (t : Side)
    (r : Coeff k I) {x : Module.Dual (S k I) (I → S k I)}
    (h : Agree (line k i) (rowAll (fun j : I => put (t.axes j))) x) :
    Agree (line k i) (DiagonalMixed.point (fun j => embedPotential (b j)) t.axes r) (contract x) := by
  apply Agree.factor h
  apply Agree.pi
  intro j
  rw [line_vector hb i hi t,Pi.zero_apply,map_zero]

theorem point_right (hb : Clean T b) (i : Option I) (hi : freeAxis T i) :
    Agree (line k i) (DiagonalMixed.point (fun j => embedPotential (b j)) y ratio) 0 := by
  have h : Agree (line k i) (rowAll (fun j : I => put (y (R:=Periodic k) j))) 0 := by
    apply Agree.zero_row
    intro j
    rw [line_put,cut_y,map_zero]
  have q := point_restrict hb i hi .second ratio h
  rw [map_zero] at q
  exact q

theorem point_left (hb : Clean T b) (i : Option I) (hi : freeAxis T i) :
    Agree (line k i) (DiagonalMixed.point (fun j => embedPotential (b j)) z 1)
      ((aTuple i : S k I) • dir (S k I) i) := by
  cases i with
  | none =>
    have h : Agree (line k (none : Option I)) (rowAll (fun j : I => put (z (R:=Periodic k) j))) 0 := by
      apply Agree.zero_row
      intro j
      rw [line_put,cut_z,if_neg (by simp),map_zero]
    have q := point_restrict hb none hi .first 1 h
    rw [map_zero] at q
    rw [dir,smul_zero]
    exact q
  | some i =>
    have h : Agree (line k (some i)) (rowAll (fun j : I => put (z (R:=Periodic k) j)))
        ((aTuple (some i) : S k I) • (LinearMap.proj i : Module.Dual (S k I) (I → S k I))) := by
      apply Agree.one_row
      intro j
      rw [line_put,cut_z,aTuple,line_put,map_sub,cut_z,if_pos rfl,cut_y,sub_zero]
      by_cases e : i = j
      · subst j; rw [if_pos rfl,if_pos rfl]
      · rw [if_neg e,if_neg (by simp [e]),map_zero]
    have q := point_restrict hb (some i) hi .first 1 h
    rw [map_smul] at q
    exact q

theorem line_pair (hb : Splits F b) (hc : Clean T b) (i : Option I) (hi : freeAxis T i)
    (f : End (Coeff k I) I) :
    Agree (line k i) ((pair (embed_split hb)).D f)
      ((aTuple i : S k I) • (dir (S k I) i * f)) := by
  have e := ((point_left hc i hi).mul_right f).sub
    ((point_right hc i hi).mul_left (parity f))
  rw [mul_zero,sub_zero,smul_mul_assoc] at e
  exact e

#print axioms point_left
#print axioms point_right
#print axioms line_pair
end HigherReconstruction.Characteristic.K
