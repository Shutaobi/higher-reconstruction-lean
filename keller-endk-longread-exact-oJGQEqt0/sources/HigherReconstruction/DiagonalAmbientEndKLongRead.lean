import HigherReconstruction.DiagonalAmbientEndKShortReads
import HigherReconstruction.DiagonalAmbientDerivativeWalkSupport

/-! # Read the actual corrected point representative before cohomology. -/
noncomputable section

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open FormalDiagonalHessian FormalDiagonalSubstitution FormalSeriesPartial
  DiagonalPowerBoxes DiagonalOrdinary DiagonalWeights DiagonalMixed
open PointRecovery.Morita PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open BarTriangular BarCoderivation BarMarked
open Characteristic.DiagonalBar.Paint
universe u v
variable {k : Type u} [Field k] [CharZero k]
  {I : Type v} [Fintype I] [DecidableEq I] {b : I → P k I} {F : P k I}
variable (hb : Splits F b) (j : I) (hj : coordDeriv (R:=k) j F = 0)
local notation "B" => Table.single (ordinaryAlgebra b)
local notation "N" => fullFrame b
local notation "V₀" => Vector.velocity j hb hj
local notation "V₁" => Signed.toWalk N V₀

set_option maxHeartbeats 660000
set_option maxRecDepth 5000

private theorem spell_arity_bound {x y : Unit} (w : Walk B x y) :
    Signed.spell N w ∈ AtLeast k (Index k (∅ : Finset I)) w.arity := by
  induction w with
  | nil =>
    rw [Walk.arity_nil,Signed.spell_nil]
    exact atLeast_zero _
  | cons a w ih =>
    rw [Walk.arity_cons,Signed.spell_cons,Nat.add_comm w.arity 1]
    exact atLeast_mul (atLeast_letter _) ih

theorem velocity_term_many {x y : Unit} {n : ℤ} (w : Walk B x y)
    (e : w.deg+1=n) (h : 2 ≤ w.arity) :
    (V₁).terms w e = 0 := by
  have hc : BarTriangular.counit k (Index k (∅ : Finset I)) (Signed.spell N w) = 0 := by
    cases w with
    | nil => rw [Walk.arity_nil] at h; omega
    | cons a w => rw [Signed.spell_cons,map_mul,BarTriangular.counit_letter,zero_mul]
  apply Subtype.ext
  change ((V₁).terms w e).val = 0
  rw [velocity_decoded_term,velocity_symbol_read,
    corestrict_atLeast_two (atLeast_mono (spell_arity_bound w) h),hc,
    map_zero,zero_smul,sub_zero,map_zero]
#print axioms velocity_term_many
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
