import D5ActualAffineCBHTraceOrdinaryOrigin
import Mathlib.Algebra.Algebra.Tower

/-! The ordinary zero Cartan point and the explicit scalar tower for
it; later exact path and matrix tests use this same coefficient map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase

universe u v
variable (K : Type u) [Field K] [CharZero K]

theorem traceOrdinaryOrigin_Cartan (j : Fin 5) :
    traceOrdinaryOrigin K (originalCBHTraceCartanRead K j) = 0 := by
  let f : OriginalParameters K →ₐ[K] K := MvPolynomial.aeval (fun _ : Fin 5 => (0 : K))
  change f ((originalKMFullAffineMomentBaseAlgEquiv K) (originalCBHTraceCartanRead K j)) = 0
  rw [originalCBHTraceCartanRead_toKM]
  exact MvPolynomial.aeval_X _ j

omit [CharZero K] in
theorem traceOrdinaryZeroMoment :
    (fun _ : Option V => (0 : K)) = actualD5AffineMoment (fun _ : Fin 5 => (0 : K)) := by
  funext v
  cases v with
  | none => simp [actualD5AffineMoment]
  | some j => fin_cases j <;> simp [actualD5AffineMoment, Weyl.momentE]

def traceOriginFieldAlgebra : Algebra (ActualCBHAffineTraceBase K) K :=
  (traceOrdinaryOrigin K).toRingHom.toAlgebra

variable (A : Type v) [Ring A] [Algebra K A]

def traceOriginAlgebra : Algebra (ActualCBHAffineTraceBase K) A :=
  let f : ActualCBHAffineTraceBase K →+* A := (algebraMap K A).comp (traceOrdinaryOrigin K).toRingHom
  f.toAlgebra' (fun r a => Algebra.commutes (traceOrdinaryOrigin K r) a)

theorem traceOriginTower :
    letI : Algebra (ActualCBHAffineTraceBase K) K := traceOriginFieldAlgebra K
    letI : Algebra (ActualCBHAffineTraceBase K) A := traceOriginAlgebra K A
    IsScalarTower (ActualCBHAffineTraceBase K) K A := by
  letI := traceOriginFieldAlgebra K
  letI := traceOriginAlgebra K A
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

#print axioms traceOrdinaryOrigin_Cartan
#print axioms traceOrdinaryZeroMoment
#print axioms traceOriginTower
end AffinePresentation
