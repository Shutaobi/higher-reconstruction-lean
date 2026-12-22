import D5ActualAffineCBHTraceExtendingCorner

/-! Three exact closed word combinations at the original extending vertex,
in the traversal and fork signs of the independently presented TracePi.
These are the uncorrected words of Boddington, Definition 7.2 (for D₅).
No trace-zero relation or comparison with the Wire ring is asserted here. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open Edge
universe u
variable (K : Type u) [Field K]

def traceBoddingtonForkDifference : TracePi K :=
  X (traceParam K) Edge.plus * X (traceParam K) qplus -
    X (traceParam K) Edge.minus * X (traceParam K) qminus

def traceBoddingtonAba : TraceExtendingCorner K :=
  IdempotentCorner.compress (traceE0 K)
    (U (traceParam K) * (X (traceParam K) v₁ * X (traceParam K) u₁) *
      Z (traceParam K))

def traceBoddingtonAcdA : TraceExtendingCorner K :=
  IdempotentCorner.compress (traceE0 K)
    (U (traceParam K) *
      (X (traceParam K) u₂ * traceBoddingtonForkDifference K * X (traceParam K) v₂) *
      Z (traceParam K))

def traceBoddingtonAcdBa : TraceExtendingCorner K :=
  IdempotentCorner.compress (traceE0 K)
    (U (traceParam K) *
      (X (traceParam K) u₂ * traceBoddingtonForkDifference K * X (traceParam K) v₂ *
        X (traceParam K) v₁ * X (traceParam K) u₁) * Z (traceParam K))

theorem traceBoddingtonClosedWord_val (x : TracePi K) :
    (IdempotentCorner.compress (traceE0 K)
      (U (traceParam K) * x * Z (traceParam K))).val =
      U (traceParam K) * x * Z (traceParam K) := by
  have hU : traceE0 K * U (traceParam K) = U (traceParam K) := by
    simpa only [traceE0, e, U, map_mul] using
      q_rel (traceParam K) Relation.sourceOut
  have hZ : Z (traceParam K) * traceE0 K = Z (traceParam K) := by
    simpa only [traceE0, e, Z, map_mul] using
      q_rel (traceParam K) Relation.targetBack
  calc
    _ = traceE0 K * (U (traceParam K) * x * Z (traceParam K)) * traceE0 K :=
      IdempotentCorner.compress_val _ _
    _ = (traceE0 K * U (traceParam K)) * x *
        (Z (traceParam K) * traceE0 K) := by simp only [mul_assoc]
    _ = _ := by rw [hU, hZ]

#print axioms traceBoddingtonAba
#print axioms traceBoddingtonAcdA
#print axioms traceBoddingtonAcdBa
#print axioms traceBoddingtonClosedWord_val
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
end
