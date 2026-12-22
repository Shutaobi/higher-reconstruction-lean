import D5ActualOriginalOldPuNativeDilation
import D5ActualOriginalWireDilationCartanRead
import D5ActualOriginalSixthOffPointWireRead

/-! First non-Cartan coordinate of the old sixth-chart square:
the original Wire Ẑ has weight two. Keep the minus in the 4917
comparison to Cartan coordinate 1 on both sides. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HROriginalKMOriginalCartanBase HROriginalSecondChartOriginalSurface HROriginalResidualOffWireReads
universe u
variable (K : Type u) [Field K]

theorem originalWireUnitDilation_reads_ZMark (i : K) (hi : i^2 = -1) (s : Kˣ) :
    originalWireUnitDilation i hi s (originalWireZMark K) =
      originalBToSurface K (MvPolynomial.C ((s : K)^2)) * originalWireZMark K := by
  let q := Ideal.Quotient.mk (ActualCartanUniversalIdeal K)
  let e := actualWireCartanSurfaceEquiv K i hi
  have hz : e.symm (q (MvPolynomial.X 1)) = -originalWireZMark K := by
    change e.symm (q (MvPolynomial.X 1)) =
      -Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K)
        (MvPolynomial.C (HROriginalWireBase.z K))
    rw [actualWireCartanSurfaceEquiv_symm_mk, cartanWireRaw_X1, map_neg]
  have h := originalWireUnitDilation_reads_fibre K i hi s (1 : Fin 3)
  change originalWireUnitDilation i hi s (e.symm (q (MvPolynomial.X 1))) =
    originalBToSurface K (MvPolynomial.C ((s : K)^2)) * e.symm (q (MvPolynomial.X 1)) at h
  rw [hz, map_neg, mul_neg] at h
  exact neg_injective h

variable [CharZero K]

theorem originalOldPuNativeDilation_reads_WireZ (i : K) (hi : i^2 = -1) (s : Kˣ) :
    originalOldPuNativeDilation K s (originalSixthSurfaceScalar K (originalWireZMark K)) =
      originalSixthSurfaceScalar K (originalWireUnitDilation i hi s (originalWireZMark K)) := by
  have hc (a : K) : originalSixthSurfaceScalar K (originalBToSurface K (MvPolynomial.C a)) =
      oldUBaseToPu K (MvPolynomial.C a) := by
    calc
      _ = oldUPuBScalar K (MvPolynomial.C a) :=
        DFunLike.congr_fun (originalSixthSurfaceScalar_Cartan K) (MvPolynomial.C a)
      _ = _ := by
        change oldUBaseToPu K (MvPolynomial.rename OldUParam.root (MvPolynomial.C a)) = _
        rw [MvPolynomial.rename_C]
  rw [originalWireUnitDilation_reads_ZMark, map_mul, hc, originalSixthSurfaceScalar_Z,
    originalOldPuNativeDilation_read, originalOldPuBaseDilation_Z, map_mul]

#print axioms originalWireUnitDilation_reads_ZMark
#print axioms originalOldPuNativeDilation_reads_WireZ
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
