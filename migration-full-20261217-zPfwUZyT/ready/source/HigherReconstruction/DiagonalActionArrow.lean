import HigherReconstruction.DiagonalActionOperator

/-! # Acting by the right regular arrow on actual cycles -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
open DiagonalTensor
open DiagonalDGA DiagonalEnriched DiagonalComparison DiagonalClasses DiagonalEnd DiagonalResidue
variable [CharZero k] {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalAction
variable {n : ℤ}

variable {m t : ℤ}

theorem arrow_mul (e : n+m=t) (x : cycles (flatB b) n) (y : cycles (ordinaryK b) m) :
    (byArrow (Q := (absoluteAlgebra b).source) (X := ()) (M := diagonalModule hb) (n:=n) (m:=m) (t:=t) e
      x (arrow (b:=b) (m:=m) y)).val.val = x.val.val * y.val.val := by
  rw [byArrow_val]
  have h := action_simple_right hb m (add_zero m) e x.val y.val
  rw [arrow_val]
  exact h

theorem arrow_one (y : cycles (flatB b) m) :
    byArrow (Q := (absoluteAlgebra b).source) (X := ()) (M := diagonalModule hb) (zero_add m)
      (reduceCycle (constantMap k I) (bUnit hb)) (arrow (b:=b) (onCycles (unbase b) m y)) = y := by
  apply flat_ext (b:=b) (n:=m)
  rw [arrow_mul,u_op,unbase_op,one_mul]

theorem arrow_product (x : cycles (flatB b) n) (y : cycles (ordinaryK b) m) :
    onCycles (unbase b) (n+m) (byArrow (Q := (absoluteAlgebra b).source) (X := ()) (M := diagonalModule hb) rfl x (arrow (b:=b) y)) =
      cmul b (n:=n) (m:=m) (onCycles (unbase b) n x) y := by
  apply ordinary_ext (b:=b) (n:=n+m)
  rw [unbase_op,arrow_mul,cmul_op,unbase_op]

#print axioms arrow_mul
#print axioms arrow_one
#print axioms arrow_product
end
end HigherReconstruction.DiagonalOrdinary
