import D5ActualAffineCBHTraceMarkedUniversal
import Mathlib.Algebra.MvPolynomial.Eval

/-! The ordinary origin of the actual trace-zero parameter base.
It is the literal Cartan zero under the verified marked base
identification, distinct from a later geometric completion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase

universe u
variable (K : Type u) [Field K] [CharZero K]

def traceOrdinaryOrigin : ActualCBHAffineTraceBase K →ₐ[K] K :=
  (MvPolynomial.aeval (fun _ : Fin 5 => (0 : K))).comp
    (originalKMFullAffineMomentBaseAlgEquiv K).toAlgHom

theorem traceOrdinaryOrigin_param (v : Option V) :
    traceOrdinaryOrigin K (traceParam K v) = 0 := by
  let f : OriginalParameters K →ₐ[K] K := MvPolynomial.aeval (fun _ : Fin 5 => (0 : K))
  change f ((originalKMFullAffineMomentBaseAlgEquiv K)
    (actualCBHTraceClass K (MvPolynomial.X v))) = 0
  rw [originalKMFullAffineMomentBaseAlgEquiv_reads]
  have hf : f.toRingHom ∘ (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) =
      fun _ => 0 := funext (fun j => MvPolynomial.aeval_X _ j)
  change f.toRingHom (actualD5AffineMoment (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) v) = 0
  rw [actualD5AffineMoment_map, hf]
  cases v with
  | none => simp [actualD5AffineMoment]
  | some j => fin_cases j <;> simp [actualD5AffineMoment, Weyl.momentE]

theorem traceOrdinaryOrigin_surjective : Function.Surjective (traceOrdinaryOrigin K) :=
  fun a => ⟨algebraMap K (ActualCBHAffineTraceBase K) a, (traceOrdinaryOrigin K).commutes a⟩

#print axioms traceOrdinaryOrigin_param
#print axioms traceOrdinaryOrigin_surjective
end AffinePresentation
