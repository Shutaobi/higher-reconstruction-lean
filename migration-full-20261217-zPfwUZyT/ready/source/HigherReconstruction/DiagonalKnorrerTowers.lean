import HigherReconstruction.DiagonalKnorrerSeries
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v w a d
variable {k : Type u} [Field k] {I : Type u} {J : Type w} [Fintype I] [DecidableEq I]
    [Fintype J] {R : Type u} [CommRing R] [Algebra k R] {F : P k I}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
namespace BRTV


namespace Hyperbolic
open PointRecovery.Morita.Z2

/-- Use steps rather than Fin n+2a reindexing, so indices persist
without transports along cardinality equalities. -/
def Extra (I : Type u) : ℕ → Type u
  | 0 => I
  | n+1 => Plus (Extra I n)

omit [DecidableEq I] in
def extraFin (I : Type u) [Fintype I] : ∀ n, Fintype (Extra I n)
  | 0 => inferInstanceAs (Fintype I)
  | n+1 =>
    letI := extraFin I n
    inferInstanceAs (Fintype (Extra I n ⊕ Bool))

attribute [instance] extraFin

def extraEq (I : Type u) [DecidableEq I] : ∀ n, DecidableEq (Extra I n)
  | 0 => inferInstanceAs (DecidableEq I)
  | n+1 =>
    letI := extraEq I n
    inferInstanceAs (DecidableEq (Extra I n ⊕ Bool))

attribute [instance] extraEq

omit [DecidableEq I] in
theorem extra_card (n : ℕ) : Fintype.card (Extra I n) = Fintype.card I + 2*n := by
  induction n with
  | zero => rw [Nat.mul_zero,Nat.add_zero];rfl
  | succ n ih =>
    change Fintype.card (Extra I n ⊕ Bool) = _
    rw [Fintype.card_sum,Fintype.card_bool,ih];omega

def iterate (F : P k I) : ∀ n, P k (Extra I n)
  | 0 => F
  | n+1 => add (iterate F n)

abbrev rings (F : P k I) (n : ℕ) := Hyp (iterate F n)

omit [DecidableEq I] in
theorem iterate_nz (h : F ≠ 0) (n : ℕ) : iterate F n ≠ 0 := by
  induction n with
  | zero => exact h
  | succ n ih => exact nz ih

theorem iterate_sq (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (n : ℕ) :
    iterate F n ∈ IsLocalRing.maximalIdeal (P k (Extra I n))^2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact square ih

#print axioms extra_card
#print axioms iterate_nz
#print axioms iterate_sq

end Hyperbolic
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
