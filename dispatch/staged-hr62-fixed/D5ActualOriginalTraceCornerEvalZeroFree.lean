import D5ActualOriginalTraceCornerHomogeneousBase

/-! Evaluation of the actual extra trace variable. This sends every
original traversed path and marked vertex back to itself. No flatness
or kernel computation of the parameter quotient is used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
namespace TraceBoddingtonEvaluation
universe u
variable (K : Type u) [Field K]
local instance : Algebra (TraceBoddingtonBase K) (TracePi K) :=
  traceBoddingtonEvalZeroTargetAlgebra K

def evalLetter : Extended.Letter → TracePi K
  | .point i => e (traceParam K) i
  | .arrow a => X (traceParam K) a
  | .out => U (traceParam K)
  | .back => Z (traceParam K)

def evalFree : Free (TraceBoddingtonBase K) →ₐ[TraceBoddingtonBase K] TracePi K :=
  FreeAlgebra.lift _ (evalLetter K)

theorem evalFree_letter (l : Extended.Letter) :
    evalFree K (FreeAlgebra.ι (TraceBoddingtonBase K) l) = evalLetter K l :=
  FreeAlgebra.lift_ι_apply (evalLetter K) l

#print axioms evalFree_letter
end TraceBoddingtonEvaluation
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
end
