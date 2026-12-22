import D5ActualAffineCBHPathCartanUniversal
import D5ActualAffineCBHTraceExtendingCorner
import D5GeoActualCBHTraceCoefficientTransport

/-! The independent actual trace quotient now supplies the existing
marked initial diagram, with the six literal moments of the original
Cartan model. This says nothing about the marked dictionary for a
geometric endomorphism ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable {R : Type u} [CommRing R] {lam : Option V → R}
variable (b : Weyl.Vec R) (h : lam = actualD5AffineMoment b)

def markedFromCartan : Extended b (Pi lam) := by
  subst lam
  exact cartanMarked b

theorem markedFromCartan_E (v : Option V) : (markedFromCartan b h).E v = e lam v := by
  subst lam
  rfl

theorem markedFromCartan_universal : Universal (markedFromCartan b h) := by
  subst lam
  exact cartanMarked_isUniversal b

variable (K : Type u) [Field K] [CharZero K]

theorem traceParam_eq_originalCartan :
    traceParam K = actualD5AffineMoment (originalCBHTraceCartanRead K) :=
  funext (fun v => (originalCBHTraceCartanRead_moments K v).symm)

def traceMarked : Extended (originalCBHTraceCartanRead K) (TracePi K) :=
  markedFromCartan (originalCBHTraceCartanRead K) (traceParam_eq_originalCartan K)

theorem traceMarked_universal : Universal (traceMarked K) :=
  markedFromCartan_universal (originalCBHTraceCartanRead K) (traceParam_eq_originalCartan K)

theorem traceMarked_extending : (traceMarked K).E none = traceE0 K :=
  markedFromCartan_E (originalCBHTraceCartanRead K) (traceParam_eq_originalCartan K) none

#print axioms traceParam_eq_originalCartan
#print axioms traceMarked_universal
#print axioms traceMarked_extending
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
