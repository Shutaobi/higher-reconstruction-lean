import D5ActualOriginalCommonOffPoint
import HROriginalKMSecondChartOriginalSurfaceRing
import HROriginalKMOriginalResidualOffWireReads

/-! The common off-point evaluates the original sixth `Ẑ` and
Cartan marks through the actual raw wire projection, not new axes. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalWireBase HROriginalSecondChartOriginalSurface HROriginalResidualOffWireReads
universe u
variable (K : Type u) [Field K]

private theorem sixthOriginalWireCoeff_read (a : HROriginalWireBase.Coeff K) :
    originalSixthSurfaceScalar K
      (Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C a)) =
      oldUBaseToPu K (coeffInAmbient K a) := by
  change oldUPrincipalRead K
    (actualFirstUCutEquiv K (uRead K (Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C a)))) = _
  simp only [uRead, readSurface, Ideal.Quotient.lift_mk, RingHom.comp_apply, rawInAmbient, MvPolynomial.map_C]
  change oldUPrincipalRead K
    (firstUProductCutToChart K (firstUProductCutRead K (MvPolynomial.C (coeffInAmbient K a)))) = _
  rw [firstUProductCutToChart_read, firstURawToChart_C]
  rfl

theorem originalSixthSurfaceScalar_Z :
    originalSixthSurfaceScalar K (originalWireZMark K) = oldUBaseToPu K (oldUZ K) := by
  exact (sixthOriginalWireCoeff_read K (z K)).trans
    (congrArg (oldUBaseToPu K) (MvPolynomial.eval₂Hom_X' _ _ _))

theorem originalSixthSurfaceScalar_root (j : Fin 5) :
    originalSixthSurfaceScalar K (originalWireRootMark K j) = oldUBaseToPu K (oldURoot K j) := by
  exact (sixthOriginalWireCoeff_read K (root K j)).trans
    (congrArg (oldUBaseToPu K) (MvPolynomial.eval₂Hom_X' _ _ _))

theorem originalSixthSurfaceScalar_constant (a : K) :
    originalSixthSurfaceScalar K (Ideal.Quotient.mk (EquationIdeal K)
      (MvPolynomial.C (MvPolynomial.C a))) = oldUBaseToPu K (MvPolynomial.C a) := by
  exact (sixthOriginalWireCoeff_read K (MvPolynomial.C a)).trans
    (congrArg (oldUBaseToPu K) (MvPolynomial.eval₂Hom_C _ _ _))

variable [CharZero K]

theorem originalSixthOffPoint_reads_Z :
    originalCommonOffPu K (originalSixthSurfaceScalar K (originalWireZMark K)) = 1 := by
  rw [originalSixthSurfaceScalar_Z, originalCommonOffPu_read, originalCommonOffBase_Z]

theorem originalSixthOffPoint_reads_root (j : Fin 5) :
    originalCommonOffPu K (originalSixthSurfaceScalar K (originalWireRootMark K j)) = 0 := by
  rw [originalSixthSurfaceScalar_root, originalCommonOffPu_read, originalCommonOffBase_root]

theorem originalSixthOffPoint_reads_constant (a : K) :
    originalCommonOffPu K (originalSixthSurfaceScalar K (Ideal.Quotient.mk (EquationIdeal K)
      (MvPolynomial.C (MvPolynomial.C a)))) = a := by
  rw [originalSixthSurfaceScalar_constant, originalCommonOffPu_read]
  exact MvPolynomial.eval₂Hom_C _ _ _

#print axioms originalSixthSurfaceScalar_Z
#print axioms originalSixthSurfaceScalar_root
#print axioms originalSixthOffPoint_reads_Z
#print axioms originalSixthOffPoint_reads_root
#print axioms originalSixthOffPoint_reads_constant
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
