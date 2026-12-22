import D5GeoActualCartanCentralTjurinaOriginalSection
import D5GeoActualCartanFormalKodairaSpencer

/-! The literal first coefficient derivatives on the same original
completed target at t=0, read into its Tjurina quotient. These are
not statements about the exceptional closed fibre or analytic versality. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina

universe u
variable (K : Type u) [Field K] [CharZero K]

def originalD5CentralCoefficientDirectionRaw (v : Fin 5 → K) : Chart.Ring3 K :=
  (oldTjurinaAmbientEquiv K).symm (polynomialInclusion K ((deformationAxis K v).coeff 1))

def originalD5CentralCoefficientDirection (c : K) (v : Fin 5 → K) :
    Local.BaseRing c ⧸ originalD5TargetTimeIdeal c :=
  (originalD5TargetCentralDuValEquiv K c).symm
    (Ideal.Quotient.mk (originalD5DuValIdeal K) (originalD5CentralCoefficientDirectionRaw K v))

theorem originalTargetCentralCoefficientDirection_reads (c : K) (v : Fin 5 → K) :
    originalTargetCentralToTjurina K c (originalD5CentralCoefficientDirection K c v) =
      formalTjurinaEquiv K (actualD5FormalKodairaSpencerEquiv K v) := by
  change originalDuValToTjurina K
    ((originalD5TargetCentralDuValEquiv K c)
      ((originalD5TargetCentralDuValEquiv K c).symm
        (Ideal.Quotient.mk (originalD5DuValIdeal K) (originalD5CentralCoefficientDirectionRaw K v)))) = _
  rw [RingEquiv.apply_symm_apply, originalDuValToTjurina_mk, originalD5CentralCoefficientDirectionRaw,
    AlgEquiv.apply_symm_apply, actualD5FormalKodairaSpencerEquiv_reads, actualD5FormalKodairaSpencer,
    formalTjurinaEquiv_mk]

theorem originalTargetCentralCoefficientDirection_bijective (c : K) :
    Function.Bijective (fun v => originalTargetCentralToTjurina K c
      (originalD5CentralCoefficientDirection K c v)) := by
  let e : (Fin 5 → K) ≃ CentralTjurina.Ring K :=
    (actualD5FormalKodairaSpencerEquiv K).toEquiv.trans (formalTjurinaEquiv K).toEquiv
  have h : (e : (Fin 5 → K) → CentralTjurina.Ring K) =
      fun v => originalTargetCentralToTjurina K c (originalD5CentralCoefficientDirection K c v) :=
    funext fun v => (originalTargetCentralCoefficientDirection_reads K c v).symm
  rw [← h]
  exact e.bijective

#print axioms originalTargetCentralCoefficientDirection_reads
#print axioms originalTargetCentralCoefficientDirection_bijective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
