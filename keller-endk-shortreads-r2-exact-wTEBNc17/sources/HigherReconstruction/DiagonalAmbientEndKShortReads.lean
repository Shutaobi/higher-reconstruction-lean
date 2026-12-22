import HigherReconstruction.DiagonalAmbientEndKSymbol
import HigherReconstruction.DiagonalSignedCycles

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

set_option maxHeartbeats 560000
set_option maxRecDepth 5000

theorem velocity_decoded_term {x y : Unit} {n : ℤ} (w : Walk B x y)
    (e : w.deg+1=n) :
    ((V₁).terms w e).val =
      decode k (∅ : Finset I) (DiagonalBar.symbol V₀ (Signed.spell N w)) :=
  (full_decode ((V₁).terms w e)).symm.trans
    (congrArg (decode k (∅ : Finset I)) (Signed.toWalk_reads N V₀ w e))

#print axioms velocity_decoded_term

theorem velocity_term_nil (x : Unit) :
    (V₁).terms (.nil x) (n:=1) rfl =
      -(⟨Vector.field j (DiagonalOrdinary.D b),
        Vector.weight j (DiagonalOrdinary.D b) (D_degree b)⟩ : (ordinaryK b).X 1) := by
  apply Subtype.ext
  change ((V₁).terms (.nil x) (n:=1) rfl).val = -Vector.field j (DiagonalOrdinary.D b)
  rw [velocity_decoded_term,Signed.spell_nil,velocity_symbol_read,DiagonalBar.core_one,
    map_zero,map_one,one_smul,zero_sub,map_neg,Vector.read_correction]

#print axioms velocity_term_nil

theorem velocity_term_one {x y : Unit} {p : ℤ} (a : (ordinaryK b).X p)
    (e : (Walk.cons (L:=B) (z:=y) a (.nil x)).deg+1=p) :
    (V₁).terms (Walk.cons (z:=y) a (.nil x)) e =
      (⟨Vector.field j a.val,Vector.weight j a.val a.property⟩ : (ordinaryK b).X p) := by
  apply Subtype.ext
  change ((V₁).terms (Walk.cons (z:=y) a (.nil x)) e).val = Vector.field j a.val
  rw [velocity_decoded_term,Signed.spell_cons,Signed.spell_nil,mul_one,velocity_symbol_read,
    Characteristic.cogenerator,BarTriangular.counit_letter,zero_smul,sub_zero,
    Vector.read_unary,full_decode]

#print axioms velocity_term_one
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
