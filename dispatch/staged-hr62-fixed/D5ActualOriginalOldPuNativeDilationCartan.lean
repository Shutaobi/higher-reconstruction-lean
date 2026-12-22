import D5ActualOriginalOldPuNativeDilationV2
import D5ActualOriginalWireDilationCartanRead
import HROriginalKMSecondChartOriginalSurfaceRing

/-! Match the source dilation to the literal Cartan part of the target
Wire dilation on the same old sixth chart. This is not the other
three Wire-coordinate equalities. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HROriginalKMOriginalCartanBase HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K]

theorem originalOldPuBaseDilation_reads_Cartan (s : Kˣ) :
    (originalOldPuBaseDilation K s).comp (oldUSixthBScalar K) =
      (oldUSixthBScalar K).comp (originalOldCartanDilation K s) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalOldPuBaseDilation K s (MvPolynomial.rename OldUParam.root (MvPolynomial.C a)) =
      MvPolynomial.rename OldUParam.root (originalOldCartanDilation K s (MvPolynomial.C a))
    simp only [originalOldCartanDilation, MvPolynomial.eval₂Hom_C, MvPolynomial.rename_C,
      originalOldPuBaseDilation_C]
  · intro j
    change originalOldPuBaseDilation K s (MvPolynomial.rename OldUParam.root (MvPolynomial.X j)) =
      MvPolynomial.rename OldUParam.root (originalOldCartanDilation K s (MvPolynomial.X j))
    simp only [originalOldCartanDilation, MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.rename_C,
      MvPolynomial.rename_X]
    exact originalOldPuBaseDilation_root K s j

variable [CharZero K]

theorem originalOldPuNativeDilation_reads_Cartan (s : Kˣ) :
    (originalOldPuNativeDilation K s).toRingHom.comp (oldUPuBScalar K) =
      (oldUPuBScalar K).comp (originalOldCartanDilation K s) := by
  apply RingHom.ext
  intro b
  change originalOldPuNativeDilation K s (oldUBaseToPu K (oldUSixthBScalar K b)) =
    oldUBaseToPu K (oldUSixthBScalar K (originalOldCartanDilation K s b))
  rw [originalOldPuNativeDilation_read]
  exact congrArg (oldUBaseToPu K)
    (DFunLike.congr_fun (originalOldPuBaseDilation_reads_Cartan K s) b)

theorem originalOldPuNativeDilation_reads_WireCartan (i : K) (hi : i^2 = -1) (s : Kˣ) :
    ((originalOldPuNativeDilation K s).toRingHom.comp (originalSixthSurfaceScalar K)).comp
        (originalBToSurface K) =
      ((originalSixthSurfaceScalar K).comp (originalWireUnitDilation i hi s).toRingHom).comp
        (originalBToSurface K) := by
  apply RingHom.ext
  intro b
  change originalOldPuNativeDilation K s (originalSixthSurfaceScalar K (originalBToSurface K b)) =
    originalSixthSurfaceScalar K (originalWireUnitDilation i hi s (originalBToSurface K b))
  have hc (x : OriginalParameters K) : originalSixthSurfaceScalar K (originalBToSurface K x) =
      oldUPuBScalar K x := DFunLike.congr_fun (originalSixthSurfaceScalar_Cartan K) x
  have hw : originalWireUnitDilation i hi s (originalBToSurface K b) =
      originalBToSurface K (originalOldCartanDilation K s b) :=
    DFunLike.congr_fun (originalWireUnitDilation_reads_Cartan K i hi s) b
  rw [hc, hw, hc]
  exact DFunLike.congr_fun (originalOldPuNativeDilation_reads_Cartan K s) b

#print axioms originalOldPuBaseDilation_reads_Cartan
#print axioms originalOldPuNativeDilation_reads_Cartan
#print axioms originalOldPuNativeDilation_reads_WireCartan
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
