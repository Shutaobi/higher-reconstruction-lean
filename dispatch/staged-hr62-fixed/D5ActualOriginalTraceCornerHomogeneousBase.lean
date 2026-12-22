import D5ActualAffineCBHTraceExtendingCorner
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! A single trace variable over the literal original trace ring.
Only the extending moment changes. Evaluation at zero is the actual
coefficient map back to the intrinsic marked TracePi. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

abbrev TraceBoddingtonBase := Polynomial (ActualCBHAffineTraceBase K)

def traceBoddingtonParam : Option V → TraceBoddingtonBase K
  | none => Polynomial.X + Polynomial.C (traceParam K none)
  | some j => Polynomial.C (traceParam K (some j))

abbrev TraceBoddingtonPi := Pi (traceBoddingtonParam K)

def traceBoddingtonEvalZeroScalar : TraceBoddingtonBase K →+* ActualCBHAffineTraceBase K :=
  Polynomial.evalRingHom 0

theorem traceBoddingtonEvalZeroScalar_param (j : Option V) :
    traceBoddingtonEvalZeroScalar K (traceBoddingtonParam K j) = traceParam K j := by
  cases j with
  | none => simp [traceBoddingtonEvalZeroScalar, traceBoddingtonParam]
  | some j => simp [traceBoddingtonEvalZeroScalar, traceBoddingtonParam]

def traceBoddingtonEvalZeroTargetAlgebra : Algebra (TraceBoddingtonBase K) (TracePi K) :=
  let f : TraceBoddingtonBase K →+* TracePi K :=
    (algebraMap (ActualCBHAffineTraceBase K) (TracePi K)).comp (traceBoddingtonEvalZeroScalar K)
  f.toAlgebra' (fun r a => Algebra.commutes (traceBoddingtonEvalZeroScalar K r) a)

theorem traceBoddingtonEvalZeroTarget_smul (r : TraceBoddingtonBase K) (a : TracePi K) :
    letI := traceBoddingtonEvalZeroTargetAlgebra K
    r • a = traceBoddingtonEvalZeroScalar K r • a := rfl

#print axioms traceBoddingtonEvalZeroScalar_param
#print axioms traceBoddingtonEvalZeroTargetAlgebra
#print axioms traceBoddingtonEvalZeroTarget_smul
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
end
