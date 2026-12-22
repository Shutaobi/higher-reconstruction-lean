import D5ActualOriginalTraceCornerEvalZeroFree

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

theorem evalFree_respects :
    ∀ ⦃x y : Free (TraceBoddingtonBase K)⦄, Relation (traceBoddingtonParam K) x y →
      evalFree K x = evalFree K y := by
  intro x y h
  cases h with
  | ortho i j =>
    by_cases hij : i = j
    · simp only [pathVertex, map_mul, evalFree_letter, evalLetter, if_pos hij, e_mul]
    · simp only [pathVertex, map_mul, evalFree_letter, evalLetter, if_neg hij, map_zero, e_mul]
  | vertexUnit =>
    simpa only [pathVertex, map_add, map_one, evalFree_letter, evalLetter, e] using
      q_rel (traceParam K) (Relation.vertexUnit)
  | source a =>
    simpa only [pathVertex, pathArrow, map_mul, evalFree_letter, evalLetter, e, X] using
      q_rel (traceParam K) (Relation.source a)
  | target a =>
    simpa only [pathVertex, pathArrow, map_mul, evalFree_letter, evalLetter, e, X] using
      q_rel (traceParam K) (Relation.target a)
  | sourceOut =>
    simpa only [pathVertex, pathOut, map_mul, evalFree_letter, evalLetter, e, U] using
      q_rel (traceParam K) (Relation.sourceOut)
  | targetOut =>
    simpa only [pathVertex, pathOut, map_mul, evalFree_letter, evalLetter, e, U] using
      q_rel (traceParam K) (Relation.targetOut)
  | sourceBack =>
    simpa only [pathVertex, pathBack, map_mul, evalFree_letter, evalLetter, e, Z] using
      q_rel (traceParam K) (Relation.sourceBack)
  | targetBack =>
    simpa only [pathVertex, pathBack, map_mul, evalFree_letter, evalLetter, e, Z] using
      q_rel (traceParam K) (Relation.targetBack)
  | extra =>
    simpa only [pathVertex, pathOut, pathBack, map_mul, map_smul, evalFree_letter, evalLetter, e, U, Z,
      traceBoddingtonEvalZeroTarget_smul, traceBoddingtonEvalZeroScalar_param] using
      q_rel (traceParam K) (Relation.extra)
  | first =>
    simpa only [pathVertex, pathArrow, map_mul, map_smul, evalFree_letter, evalLetter, e, X,
      traceBoddingtonEvalZeroTarget_smul, traceBoddingtonEvalZeroScalar_param] using
      q_rel (traceParam K) (Relation.first)
  | second =>
    simpa only [pathVertex, pathArrow, pathOut, pathBack, map_mul, map_sub, map_smul,
      evalFree_letter, evalLetter, e, X, U, Z,
      traceBoddingtonEvalZeroTarget_smul, traceBoddingtonEvalZeroScalar_param] using
      q_rel (traceParam K) (Relation.second)
  | fork =>
    simpa only [pathVertex, pathArrow, map_mul, map_add, map_sub, map_smul,
      evalFree_letter, evalLetter, e, X,
      traceBoddingtonEvalZeroTarget_smul, traceBoddingtonEvalZeroScalar_param] using
      q_rel (traceParam K) (Relation.fork)
  | pos =>
    simpa only [pathVertex, pathArrow, map_mul, map_neg, map_smul, evalFree_letter, evalLetter, e, X,
      traceBoddingtonEvalZeroTarget_smul, traceBoddingtonEvalZeroScalar_param] using
      q_rel (traceParam K) (Relation.pos)
  | neg =>
    simpa only [pathVertex, pathArrow, map_mul, map_neg, map_smul, evalFree_letter, evalLetter, e, X,
      traceBoddingtonEvalZeroTarget_smul, traceBoddingtonEvalZeroScalar_param] using
      q_rel (traceParam K) (Relation.neg)

#print axioms evalFree_respects
end TraceBoddingtonEvaluation
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
end
