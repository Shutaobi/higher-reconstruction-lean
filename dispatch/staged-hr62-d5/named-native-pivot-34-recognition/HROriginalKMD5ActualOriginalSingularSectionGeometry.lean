import HROriginalKMD5ActualGenericSingularLocusSingleton
import HROriginalKMD5ActualGeometricGenericA1

/-! Original target-side geometry of the singular section in the
frozen manuscript, lines 3374–3397.  The prime lies in the literal
completed target, the reduced section has its original map to the
formal disk, and the final completion is taken from the localization
at that same prime. No resolution-fibre or tilting assertion is made. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
open GenericDoubleRoot Singular HROriginalKMGenericGeometry
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

theorem actualD5TargetReducedAbsoluteJacobianEquiv_read (f : Local.BaseRing c) :
    actualD5TargetReducedAbsoluteJacobianEquiv c
      (Ideal.Quotient.mk (actualD5TargetAbsoluteJacobian c).radical f) =
      actualD5TargetAxisRead c f := by
  change RingHom.quotientKerEquivOfSurjective (actualD5TargetAxisRead_surjective c)
    (Ideal.Quotient.mk (RingHom.ker (actualD5TargetAxisRead c)) f) = _
  exact RingHom.quotientKerEquivOfSurjective_apply_mk (actualD5TargetAxisRead_surjective c) f

theorem actualD5AxisGenericLocal_same_original_point :
    OriginalD5TargetGenericLocal c =
      Localization.AtPrime (actualD5TargetAxisGenericPoint c).asIdeal := rfl

variable (L : Type u) [Field L] [Algebra (Generic K) L]

theorem actualD5CompletedTarget_originalSingularSectionGeometry
    (jacobian : CharZeroFormalHypersurfaceJacobian_Matsumura_30_4_30_8.{u})
    (disk : D5FormalAmbientRegular_032C_0AFS.{u})
    (completedRegular : RegularLocalThreeCompletion_07NY_0C0S.{u})
    (quotientComplete : NoetherianLocalCompletionQuotient_00MA.{u})
    (geometricCompletion : NoetherianHypersurfaceGeometricCompletion_00M9_00MA.{u})
    (roots : ∀ z : L, ∃ w : L, w^2 = z) :
    letI := originalD5ActualGeometricAlgebra c L
    ({p : PrimeSpectrum (Local.BaseRing c) | ¬ RegularLocalAt p.asIdeal} =
      PrimeSpectrum.zeroLocus (RingHom.ker (actualD5TargetAxisRead c) : Set (Local.BaseRing c))) ∧
    (∃ e : (Local.BaseRing c ⧸ (actualD5TargetAbsoluteJacobian c).radical) ≃+* O K,
      ∀ f : Local.BaseRing c, e (Ideal.Quotient.mk _ f) = actualD5TargetAxisRead c f) ∧
    ({p : PrimeSpectrum (Local.BaseRing c) |
        p ∈ PrimeSpectrum.basicOpen (actualD5TargetQuotient c (MvPowerSeries.X V.t)) ∧
          ¬ RegularLocalAt p.asIdeal} = {actualD5TargetAxisGenericPoint c}) ∧
    (OriginalD5TargetGenericLocal c =
      Localization.AtPrime (actualD5TargetAxisGenericPoint c).asIdeal) ∧
    Nonempty (OriginalD5ActualGeometricCompletion c L ≃ₐ[L]
      completeAt (A₁ : Chart.Ring3 L)) := by
  letI := originalD5ActualGeometricAlgebra c L
  exact ⟨actualD5CompletedTarget_singularLocus_eq_axis c jacobian,
    ⟨actualD5TargetReducedAbsoluteJacobianEquiv c, actualD5TargetReducedAbsoluteJacobianEquiv_read c⟩,
    actualD5CompletedTarget_genericSingularLocus_eq_singleton c jacobian,
    actualD5AxisGenericLocal_same_original_point c,
    originalD5ActualGeometricCompletion_A1 c L disk completedRegular quotientComplete geometricCompletion roots⟩

#print axioms actualD5TargetReducedAbsoluteJacobianEquiv_read
#print axioms actualD5AxisGenericLocal_same_original_point
#print axioms actualD5CompletedTarget_originalSingularSectionGeometry
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
