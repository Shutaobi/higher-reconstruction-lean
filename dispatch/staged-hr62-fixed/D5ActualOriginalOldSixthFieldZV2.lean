import D5ActualOriginalOldSixthFieldTensorRead
import D5ActualOriginalSixthArcPolynomialWireZ

/-! Fix the original Wire Ẑ on the actual old PuH field fibre.
The polynomial that is killed is the same Bool.true variable
before the PuH localization, regardless of whether it is empty. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthPuHPolynomial
open HROriginalSecondChartOriginalSurface HROriginalOldWireFieldFibre HROriginalResidualOffWireReads
open HROriginalKMSixthArcPolynomial
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
universe u
variable {K F : Type u} [Field K] [Field F] (rho : HROriginalWireBase.Surface K →+* F)

def originalOldSixthFieldZPolynomial : MvPolynomial Bool F :=
  MvPolynomial.X true - MvPolynomial.C (rho (originalWireZMark K))

theorem originalOldSixthFieldZPolynomial_ne_zero : originalOldSixthFieldZPolynomial rho ≠ 0 := by
  intro h
  let a := rho (originalWireZMark K)
  let e : MvPolynomial Bool F →+* F := MvPolynomial.eval (fun _ => a + 1)
  have h' := congrArg e h
  have hx : e (MvPolynomial.X true) = a + 1 := MvPolynomial.eval_X true
  have hc : e (MvPolynomial.C a) = a := MvPolynomial.eval_C a
  change e (MvPolynomial.X true - MvPolynomial.C a) = e 0 at h'
  rw [map_sub, hx, hc, map_zero, add_sub_cancel_left] at h'
  exact one_ne_zero h'

variable [CharZero K]

theorem originalOldSixthPolynomial_reads_wireZ :
    oldSixthPuHPolynomialEquiv K (originalSixthSurfaceScalar K (originalWireZMark K)) =
      algebraMap (OriginalSixthPolynomial K) (OldSixthPuHPolynomialRing K) (MvPolynomial.X true) := by
  rw [originalSixthSurfaceScalar_Z]
  change oldSixthPuHLocalizationEquiv K (oldUPuEliminationEquiv K (oldUBaseToPu K (oldUZ K))) = _
  rw [oldUPuElimination_read, oldSixthPuHLocalizationEquiv_read, originalOldSixthZ_polynomial]

def originalOldSixthFieldFromPolynomial : MvPolynomial Bool F →+* OriginalOldSixthWireField rho :=
  (originalOldSixthFieldOpenToWireFibre rho).comp
    (algebraMap (MvPolynomial Bool F) (OriginalOldSixthFieldOpen rho))

theorem originalOldSixthFieldFromPolynomial_Z :
    originalOldSixthFieldFromPolynomial rho (MvPolynomial.X true) =
      originalOldWireAffineField_scalar (originalSixthSurfaceScalar K) rho (rho (originalWireZMark K)) := by
  let q := originalSixthSurfaceScalar K
  let e := oldSixthPuHPolynomialEquiv K
  let z := originalWireZMark K
  have ho : e.symm (algebraMap (OriginalSixthPolynomial K) (OldSixthPuHPolynomialRing K)
      (MvPolynomial.X true)) = q z :=
    (congrArg e.symm (originalOldSixthPolynomial_reads_wireZ (K := K))).symm.trans (e.symm_apply_apply (q z))
  have hs : originalOldSixthFieldSpecialize rho (MvPolynomial.X true) = MvPolynomial.X true :=
    MvPolynomial.map_X (originalOldSixthFieldCartan rho) true
  have hloc : originalOldSixthFieldOpen_read rho (algebraMap (OriginalSixthPolynomial K)
      (OldSixthPuHPolynomialRing K) (MvPolynomial.X true)) =
      algebraMap (MvPolynomial Bool F) (OriginalOldSixthFieldOpen rho) (MvPolynomial.X true) :=
    (localizeAlong_read (originalOldSixthFieldSpecialize rho) (oldSixthPuHDenominator K)
      (MvPolynomial.X true)).trans
      (congrArg (algebraMap (MvPolynomial Bool F) (OriginalOldSixthFieldOpen rho)) hs)
  change originalOldSixthFieldOpenToWireFibre rho
      (algebraMap (MvPolynomial Bool F) (OriginalOldSixthFieldOpen rho) (MvPolynomial.X true)) = _
  rw [← hloc, originalOldSixthFieldOpenToWireFibre_reads_old]
  change originalOldWireAffineField_source q rho
      (e.symm (algebraMap (OriginalSixthPolynomial K) (OldSixthPuHPolynomialRing K) (MvPolynomial.X true))) = _
  rw [ho]
  exact originalOldWireAffineField_reads_wire q rho z

theorem originalOldSixthFieldFromPolynomial_killed :
    originalOldSixthFieldFromPolynomial rho (originalOldSixthFieldZPolynomial rho) = 0 := by
  have hc : originalOldSixthFieldFromPolynomial rho (MvPolynomial.C (rho (originalWireZMark K))) =
      originalOldWireAffineField_scalar (originalSixthSurfaceScalar K) rho (rho (originalWireZMark K)) :=
    originalOldSixthFieldOpenToWireFibre_reads_base rho (rho (originalWireZMark K))
  exact (map_sub (originalOldSixthFieldFromPolynomial rho) _ _).trans
    (sub_eq_zero.mpr ((originalOldSixthFieldFromPolynomial_Z rho).trans hc.symm))

#print axioms originalOldSixthFieldZPolynomial_ne_zero
#print axioms originalOldSixthPolynomial_reads_wireZ
#print axioms originalOldSixthFieldFromPolynomial_Z
#print axioms originalOldSixthFieldFromPolynomial_killed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthPuHPolynomial
end
