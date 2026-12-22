import D5GeoActualCartanCentralTjurinaFormalComparison
import D5GeoActualCartanKodairaSpencer

/-! The same actual five coefficient derivatives after passage to
the genuine formal central Tjurina quotient. No analytic-versality
or CBH-family identification is inferred from this linear isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualD5FormalKodairaSpencer (v : Fin 5 → K) : FormalRing K :=
  Ideal.Quotient.mk (formalJacobianIdeal K) (polynomialInclusion K ((deformationAxis K v).coeff 1))

def actualD5FormalKodairaSpencerEquiv : (Fin 5 → K) ≃ₗ[K] FormalRing K :=
  (actualD5KodairaSpencerEquiv K).trans (formalTjurinaAlgEquiv K).symm.toLinearEquiv

theorem actualD5FormalKodairaSpencerEquiv_reads (v : Fin 5 → K) :
    actualD5FormalKodairaSpencerEquiv K v = actualD5FormalKodairaSpencer K v := by
  change (formalTjurinaAlgEquiv K).symm (actualD5KodairaSpencerEquiv K v) =
    actualD5FormalKodairaSpencer K v
  apply (formalTjurinaAlgEquiv K).injective
  rw [AlgEquiv.apply_symm_apply, actualD5KodairaSpencerEquiv_reads]
  exact (formalTjurinaEquiv_on_polynomial K ((deformationAxis K v).coeff 1)).symm

theorem actualD5FormalKodairaSpencer_bijective : Function.Bijective (actualD5FormalKodairaSpencer K) := by
  have h : (actualD5FormalKodairaSpencerEquiv K : (Fin 5 → K) → FormalRing K) =
      actualD5FormalKodairaSpencer K := funext (actualD5FormalKodairaSpencerEquiv_reads K)
  rw [← h]
  exact (actualD5FormalKodairaSpencerEquiv K).bijective

#print axioms actualD5FormalKodairaSpencerEquiv_reads
#print axioms actualD5FormalKodairaSpencer_bijective
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
