import D5ActualAffineCBHPathPresentation
import D5ActualAffineCBHIdempotentCornerScalar
import D5ActualCBHAffineTraceBase

/-! The intrinsic extending corner of the ordinary affine D₅
presentation over the exact trace parameter quotient. No geometry
or equation model is used to define this ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K]

def traceParam (v : Option V) : ActualCBHAffineTraceBase K :=
  actualCBHTraceClass K (MvPolynomial.X v)

abbrev TracePi := Pi (traceParam K)

def traceE0 : TracePi K := e (traceParam K) none

instance : Fact (traceE0 K * traceE0 K = traceE0 K) :=
  ⟨e_none_idempotent (traceParam K)⟩

abbrev TraceExtendingCorner := IdempotentCorner.Carrier (traceE0 K)

theorem traceExtendingCorner_one_val : (1 : TraceExtendingCorner K).val = traceE0 K :=
  IdempotentCorner.one_val (traceE0 K)

theorem traceExtendingCorner_algebraMap_val (a : ActualCBHAffineTraceBase K) :
    (algebraMap (ActualCBHAffineTraceBase K) (TraceExtendingCorner K) a).val =
      algebraMap (ActualCBHAffineTraceBase K) (TracePi K) a * traceE0 K :=
  IdempotentCorner.algebraMap_val (traceE0 K) (ActualCBHAffineTraceBase K) a

def traceOutBackLoop : TraceExtendingCorner K :=
  IdempotentCorner.compress (traceE0 K) (U (traceParam K) * Z (traceParam K))

private theorem traceOutBack_ambient :
    U (traceParam K) * Z (traceParam K) =
      algebraMap (ActualCBHAffineTraceBase K) (TracePi K) (traceParam K none) * traceE0 K := by
  let T := ActualCBHAffineTraceBase K
  let lam := traceParam K
  change q lam (pathOut T) * q lam (pathBack T) =
    algebraMap T (Pi lam) (lam none) * q lam (pathVertex T none)
  rw [← map_mul]
  refine (q_rel lam Relation.extra).trans ?_
  have h : (lam none • pathVertex T none : Free T) =
      algebraMap T (Free T) (lam none) * pathVertex T none :=
    Algebra.smul_def _ _
  rw [h, map_mul, (q lam).commutes]

theorem traceOutBackLoop_scalar :
    traceOutBackLoop K = algebraMap (ActualCBHAffineTraceBase K) (TraceExtendingCorner K) (traceParam K none) := by
  let L := algebraMap (ActualCBHAffineTraceBase K) (TraceExtendingCorner K) (traceParam K none)
  have h : U (traceParam K) * Z (traceParam K) = L.val :=
    (traceOutBack_ambient K).trans (traceExtendingCorner_algebraMap_val K (traceParam K none)).symm
  calc
    traceOutBackLoop K = IdempotentCorner.compress (traceE0 K) L.val :=
      congrArg (IdempotentCorner.compress (traceE0 K)) h
    _ = L := IdempotentCorner.compress_section (traceE0 K) L

theorem traceOutBackLoop_val : (traceOutBackLoop K).val = U (traceParam K) * Z (traceParam K) :=
  (congrArg Subtype.val (traceOutBackLoop_scalar K)).trans
    ((traceExtendingCorner_algebraMap_val K (traceParam K none)).trans (traceOutBack_ambient K).symm)

#print axioms traceExtendingCorner_one_val
#print axioms traceExtendingCorner_algebraMap_val
#print axioms traceOutBackLoop_scalar
#print axioms traceOutBackLoop_val
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
