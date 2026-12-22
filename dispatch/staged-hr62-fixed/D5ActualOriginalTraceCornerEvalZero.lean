import D5ActualOriginalTraceCornerEvalZeroRelations

/-! Evaluation of the actual extra trace variable. This sends every
original traversed path and marked vertex back to itself. No flatness
or kernel computation of the parameter quotient is used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open TraceBoddingtonEvaluation
universe u
variable (K : Type u) [Field K]
local instance : Algebra (TraceBoddingtonBase K) (TracePi K) :=
  traceBoddingtonEvalZeroTargetAlgebra K

def traceBoddingtonEvalZero : TraceBoddingtonPi K →ₐ[TraceBoddingtonBase K] TracePi K :=
  RingQuot.liftAlgHom _ ⟨evalFree K, evalFree_respects K⟩

private theorem evalZero_letter (l : Extended.Letter) :
    traceBoddingtonEvalZero K
      (q (traceBoddingtonParam K) (FreeAlgebra.ι (TraceBoddingtonBase K) l)) =
      evalLetter K l :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ (evalFree K) (evalFree_respects K) _).trans
    (evalFree_letter K l)

theorem traceBoddingtonEvalZero_marks :
    (∀ i, traceBoddingtonEvalZero K (e (traceBoddingtonParam K) i) = e (traceParam K) i) ∧
    (∀ a, traceBoddingtonEvalZero K (X (traceBoddingtonParam K) a) = X (traceParam K) a) ∧
    traceBoddingtonEvalZero K (U (traceBoddingtonParam K)) = U (traceParam K) ∧
    traceBoddingtonEvalZero K (Z (traceBoddingtonParam K)) = Z (traceParam K) :=
  ⟨fun i => evalZero_letter K (.point i), fun a => evalZero_letter K (.arrow a),
    evalZero_letter K .out, evalZero_letter K .back⟩

#print axioms traceBoddingtonEvalZero
#print axioms traceBoddingtonEvalZero_marks
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
end
