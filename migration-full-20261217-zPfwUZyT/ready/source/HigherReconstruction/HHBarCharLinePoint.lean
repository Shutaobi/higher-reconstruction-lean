import HigherReconstruction.HHBarCharFreeAxis
import HigherReconstruction.HHBarCharLine

/-! Evaluation of all scalar factors on the actual normal lines. -/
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


omit [CharZero k] in
theorem origin_line (i : Option I) (x : S k I) :
    origin k I (specialize (line k i x)) = origin k I (specialize x) := by
  ext q
  rw [origin_coeff,origin_coeff,specialize,line,AddMonoidAlgebra.mapRangeRingHom_apply,
      AddMonoidAlgebra.mapRangeRingHom_apply,AddMonoidAlgebra.mapRangeRingHom_apply]
  exact baseResidue_cut i (x q)

omit [CharZero k] in
theorem y_zero (i : Option I) (f : P k I) (hf : constantCoeff f = 0) :
    cutLine k i (subst y (embedPotential f)) = 0 := by
  let g := (cutLine k i).comp Side.second.insert
  have h (j : I) : g (X j) = 0 := by
    rw [show g (X j) = cutLine k i (Side.second.insert (X j)) from rfl,Side.insert_X]
    exact cut_y _ _
  change cutLine k i (subst (Side.axes Side.second) (embedPotential f)) = _
  rw [← Side.insert_apply]
  change g f = 0
  rw [Flow.test_origin g h f,hf,map_zero,map_zero]

theorem z_zero (i : Option I) (hi : freeAxis T i) (f : P k I) (hf : constantCoeff f = 0)
    (hd : ∀ j ∈ T, coordDeriv (R:=k) j f = 0) :
    cutLine k i (subst z (embedPotential f)) = 0 := by
  let g := (cutLine k i).comp Side.first.insert
  have h (j : I) (hj : i ≠ some j) : g (X j) = 0 := by
    rw [show g (X j) = cutLine k i (Side.first.insert (X j)) from rfl,Side.insert_X]
    exact (cut_z i j).trans (if_neg hj)
  change cutLine k i (subst (Side.axes Side.first) (embedPotential f)) = _
  rw [← Side.insert_apply]
  change g f = 0
  suffices e : g f = g (MvPowerSeries.C (constantCoeff f)) by rw [e,hf,map_zero,map_zero]
  cases i with
  | none => exact Flow.test_origin g (fun j => h j (by simp)) _
  | some a =>
    exact Flow.test_axis a g (fun j hj => h j (by simp [Ne.symm hj])) (hd a hi)

def Clean (T : Finset I) (b : I → P k I) : Prop :=
  Adapted T b ∧ ∀ i, constantCoeff (b i) = 0

theorem line_vector (hb : Clean T b) (i : Option I) (hi : freeAxis T i)
    (t : Side) (r : Coeff k I) (j : I) :
    line k i (DiagonalMixed.vector (fun a => embedPotential (b a)) t.axes r j) = 0 := by
  have e : cutLine k i (subst t.axes (embedPotential (b j))) = 0 := by
    cases t with
    | first => exact z_zero i hi _ (hb.2 j) (fun a h => hb.1.2 a h j)
    | second => exact y_zero i _ (hb.2 j)
  rw [DiagonalMixed.vector,map_mul,line_put,map_mul,e,mul_zero,map_zero,mul_zero]

theorem line_b (hf : constantCoeff F = 0) (hm : Flow.Maximal T F) (i j : Option I)
    (hj : freeAxis T j) :
    line k i (period * bTuple (embedPotential F) j) = 0 := by
  cases j with
  | none => rw [map_mul,bTuple,line_put,y_zero i F hf,map_zero,mul_zero]
  | some j => rw [bTuple_some_zero hm hj,mul_zero,map_zero]

#print axioms origin_line
#print axioms line_vector
#print axioms line_b
end HigherReconstruction.Characteristic.K
