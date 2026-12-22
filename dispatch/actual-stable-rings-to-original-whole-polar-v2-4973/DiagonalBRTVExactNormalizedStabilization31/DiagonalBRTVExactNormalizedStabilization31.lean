import HigherReconstruction.DiagonalSelectedTwMixed
import HigherReconstruction.PeifferKnorrerStableContact

/-! Stabilize the exact polar normalizer, with both unchanged paired
axis sets. The residual contact is the chosen one underlying
A.normalized, and the old power series are literally the two iterate
potentials. No quotient isomorphism is passed off as an ambient map.
At level zero use the original A.contact itself. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian
open BRTV BRTV.Hyperbolic HHPrimitive
open scoped Classical
variable {k I J : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] [Fintype J]
variable (A : Split k I J)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 180000

theorem contact_normalized_iterate31 (roots : Block.RootCondition k) (n : ℕ) :
    Contact (BRTV.Hyperbolic.iterate A.potential n)
      (BRTV.Hyperbolic.iterate A.normalized.potential n) := by
  cases n with
  | zero => exact A.contact
  | succ n =>
      let B := A.regularSplit
      have hp : Contact A.h B.h := A.residual_contact
      have ho : (A.iterate (n+1)).o.isSome = (B.iterate (n+1)).o.isSome :=
        calc
          (A.iterate (n+1)).o.isSome = A.o.isSome := A.iterate_o (n+1)
          _ = B.o.isSome := rfl
          _ = (B.iterate (n+1)).o.isSome := (B.iterate_o (n+1)).symm
      have hr : Contact (A.iterate (n+1)).h (B.iterate (n+1)).h :=
        (A.iterate_h (n+1)).symm.trans (hp.trans (B.iterate_h (n+1)))
      have hc := (A.iterate (n+1)).extend_contact (B.iterate (n+1)) roots ho hr rfl
      rw [A.iterate_potential (n+1), B.iterate_potential (n+1)] at hc
      exact hc

theorem normalized_iterate_ring31 (roots : Block.RootCondition k) (n : ℕ) :
    Nonempty (rings A.potential n ≃ₐ[k] rings A.normalized.potential n) :=
  (A.contact_normalized_iterate31 roots n).quotient

#print axioms contact_normalized_iterate31
#print axioms normalized_iterate_ring31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
