import D5ActualAffineCBHTraceOrdinaryPathSurj
import D5ActualAffineCBHTraceOrdinaryCornerRead

/-! Surjectivity of the actual corner specialization uses its own
idempotent compression, not a change to an abstract corner. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation

universe u
variable (K : Type u) [Field K] [CharZero K]

theorem traceOrdinaryCornerRead_surjective : Function.Surjective (traceOrdinaryCornerRead K) := by
  intro x
  obtain ⟨a, ha⟩ := traceOrdinaryPathRead_surjective K x.val
  refine ⟨IdempotentCorner.compress (traceE0 K) a, Subtype.ext ?_⟩
  have he : traceOrdinaryPathRead K (traceE0 K) = traceOrdinaryE0 K :=
    traceOrdinaryPathRead_extending K
  simp only [traceOrdinaryCornerRead_val, IdempotentCorner.compress_val, map_mul,
    he, ha, x.property.1, x.property.2]

#print axioms traceOrdinaryCornerRead_surjective
end AffinePresentation
