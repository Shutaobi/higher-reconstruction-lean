import D5ActualOriginalOldResidualWireFibreSurj
import D5ActualFibrePrimeChains

/-! Every actual old V chart fibre is a quotient of its nonzero
fixed-Wire-Z plane curve. The only named dimension input is the
field polynomial height bound (Stacks 00OQ and 00KD). -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine HigherReconstruction.D5Contact.Formal.Geometry.Height
open HROriginalResidualOffWireReads
universe u
variable {K F : Type u} [Field K] [Field F]
variable (r : Fin 5) (rho : HROriginalWireBase.Surface K →+* F)

abbrev OriginalOldResidualFieldEquationIdeal : Ideal (MvPolynomial Bool F) :=
  Ideal.span ({originalOldResidualWireFibrePolynomial r rho} : Set (MvPolynomial Bool F))

def originalOldResidualFieldQuotient :
    (MvPolynomial Bool F ⧸ OriginalOldResidualFieldEquationIdeal r rho) →+*
      OriginalOldResidualField r rho :=
  Ideal.Quotient.lift _ (originalOldResidualFieldMap r rho) (by
    have h : OriginalOldResidualFieldEquationIdeal r rho ≤ RingHom.ker (originalOldResidualFieldMap r rho) := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact originalOldResidualWireFibrePolynomial_killed r rho
    exact fun _ ha => RingHom.mem_ker.mp (h ha))

theorem originalOldResidualFieldQuotient_surjective :
    Function.Surjective (originalOldResidualFieldQuotient r rho) := by
  intro z
  obtain ⟨x, hx⟩ := originalOldResidualFieldMap_surjective r rho z
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  simpa only [originalOldResidualFieldQuotient, Ideal.Quotient.lift_mk] using hx

theorem originalOldResidualField_no_two [CharZero F] (dim₂ : ActualPolynomialFibreDimensionTwo F)
    (P : Ideal (OriginalOldResidualField r rho)) (hP : P.IsPrime) : ¬ Two ⊥ P :=
  no_two_of_killed_nonzero (originalOldResidualFieldMap r rho)
    (unitScaled_of_surjective _ (originalOldResidualFieldMap_surjective r rho)) dim₂
    (actualPivotFibreEquation_ne_zero (fun j => rho (originalWireRootMark K j)) r (rho (originalWireZMark K)))
    (originalOldResidualWireFibrePolynomial_killed r rho) P hP

#print axioms originalOldResidualFieldQuotient_surjective
#print axioms originalOldResidualField_no_two
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
