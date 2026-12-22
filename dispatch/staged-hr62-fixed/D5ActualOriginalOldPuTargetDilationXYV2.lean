import D5ActualOriginalWireDilationCartanRead
import D5ActualOriginalOldPuWireXYRead

/-! Read weights four and three in the literal Wire coordinates.
The conversion in 4917 multiplies X by the fixed ground i and
changes the sign on Y, and neither change affects its weight. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HROriginalKMOriginalCartanBase HROriginalResidualOffWireReads
universe u
variable (K : Type u) [Field K]

theorem originalWireUnitDilation_reads_XMark (i : K) (hi : i^2 = -1) (s : Kˣ) :
    originalWireUnitDilation i hi s (originalOldPuWireXMark K) =
      originalBToSurface K (MvPolynomial.C ((s : K)^4)) * originalOldPuWireXMark K := by
  let e := actualWireCartanSurfaceEquiv K i hi
  let q := Ideal.Quotient.mk (ActualCartanUniversalIdeal K)
  let z := e.symm (q (MvPolynomial.X 0))
  let ci := originalBToSurface K (MvPolynomial.C i)
  have hx' : e (originalOldPuWireXMark K) =
      actualCartanUniversalScalar (MvPolynomial.C i) * q (MvPolynomial.X 0) := by
    change actualWireCartanSurfaceEquiv K i hi (Ideal.Quotient.mk
      (HROriginalWireBase.EquationIdeal K) (HROriginalWireBase.x K)) = _
    rw [actualWireCartanSurfaceEquiv_mk, wireCartanRaw_X, map_mul]
    rfl
  have hx : originalOldPuWireXMark K = ci * z := by
    apply e.injective
    have hc : e ci = actualCartanUniversalScalar (MvPolynomial.C i) :=
      actualWireCartanSurfaceEquiv_originalB K i hi _
    have hz : e z = q (MvPolynomial.X 0) := e.apply_symm_apply _
    rw [hx', map_mul, hc, hz]
  have hs : originalWireUnitDilation i hi s z =
      originalBToSurface K (MvPolynomial.C ((s : K)^4)) * z :=
    originalWireUnitDilation_reads_fibre K i hi s (0 : Fin 3)
  have hc : originalWireUnitDilation i hi s ci = ci := by
    have hc' := DFunLike.congr_fun (originalWireUnitDilation_reads_Cartan K i hi s) (MvPolynomial.C i)
    change originalWireUnitDilation i hi s ci =
      originalBToSurface K (originalOldCartanDilation K s (MvPolynomial.C i)) at hc'
    rw [originalOldCartanDilation, MvPolynomial.eval₂Hom_C] at hc'
    exact hc'
  calc
    _ = originalWireUnitDilation i hi s (ci * z) := congrArg (originalWireUnitDilation i hi s) hx
    _ = ci * (originalBToSurface K (MvPolynomial.C ((s : K)^4)) * z) := by rw [map_mul, hc, hs]
    _ = originalBToSurface K (MvPolynomial.C ((s : K)^4)) * (ci * z) :=
      mul_left_comm ci _ z
    _ = _ := by rw [← hx]

theorem originalWireUnitDilation_reads_YMark (i : K) (hi : i^2 = -1) (s : Kˣ) :
    originalWireUnitDilation i hi s (originalWireYMark K) =
      originalBToSurface K (MvPolynomial.C ((s : K)^3)) * originalWireYMark K := by
  let q := Ideal.Quotient.mk (ActualCartanUniversalIdeal K)
  let e := actualWireCartanSurfaceEquiv K i hi
  have hz : e.symm (q (MvPolynomial.X 2)) = -originalWireYMark K := by
    change e.symm (q (MvPolynomial.X 2)) =
      -Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) (HROriginalWireBase.y K)
    rw [actualWireCartanSurfaceEquiv_symm_mk, cartanWireRaw_X2, map_neg]
  have h := originalWireUnitDilation_reads_fibre K i hi s (2 : Fin 3)
  change originalWireUnitDilation i hi s (e.symm (q (MvPolynomial.X 2))) =
    originalBToSurface K (MvPolynomial.C ((s : K)^3)) * e.symm (q (MvPolynomial.X 2)) at h
  rw [hz, map_neg, mul_neg] at h
  exact neg_injective h

#print axioms originalWireUnitDilation_reads_XMark
#print axioms originalWireUnitDilation_reads_YMark
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
