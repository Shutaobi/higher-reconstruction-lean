import D5ActualOriginalOldPuDilationAffineA
import D5ActualOriginalOldPuTargetDilationXY

/-! Source and target unit dilations agree on the two remaining
literal Wire coordinates of the old Pu chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HROriginalKMOriginalCartanBase HROriginalSecondChartOriginalSurface HROriginalResidualOffWireReads
universe u
variable (K : Type u) [Field K]

private theorem originalOldPuDilation_WireGround (a : K) :
    originalSixthSurfaceScalar K (originalBToSurface K (MvPolynomial.C a)) =
      oldUBaseToPu K (MvPolynomial.C a) := by
  calc
    _ = oldUPuBScalar K (MvPolynomial.C a) :=
      DFunLike.congr_fun (originalSixthSurfaceScalar_Cartan K) (MvPolynomial.C a)
    _ = _ := by
      change oldUBaseToPu K (MvPolynomial.rename OldUParam.root (MvPolynomial.C a)) = _
      rw [MvPolynomial.rename_C]

variable [CharZero K]

theorem originalOldPuNativeDilation_reads_WireX (i : K) (hi : i^2 = -1) (s : Kˣ) :
    originalOldPuNativeDilation K s (originalSixthSurfaceScalar K (originalOldPuWireXMark K)) =
      originalSixthSurfaceScalar K (originalWireUnitDilation i hi s (originalOldPuWireXMark K)) := by
  simp only [originalWireUnitDilation_reads_XMark, originalOldPuSurfaceScalar_reads_X,
    map_add, map_mul, originalOldPuDilation_WireGround, originalOldPuNativeDilation_reads_A,
    originalOldPuNativeDilation_read, originalOldPuBaseDilation_P, map_pow]
  ring

theorem originalOldPuNativeDilation_reads_WireY (i : K) (hi : i^2 = -1) (s : Kˣ) :
    originalOldPuNativeDilation K s (originalSixthSurfaceScalar K (originalWireYMark K)) =
      originalSixthSurfaceScalar K (originalWireUnitDilation i hi s (originalWireYMark K)) := by
  let t : OldUPrincipal K := oldUBaseToPu K (MvPolynomial.C (s : K))
  let u' : OldUPrincipal K := oldUBaseToPu K (MvPolynomial.C ((s⁻¹ : Kˣ) : K))
  have hu : u'*t = 1 := by
    change oldUBaseToPu K (MvPolynomial.C ((s⁻¹ : Kˣ) : K)) *
      oldUBaseToPu K (MvPolynomial.C (s : K)) = 1
    rw [← map_mul, ← map_mul]
    simp
  have hp : u'*t^4 = t^3 := by
    calc
      _ = (u'*t)*t^3 := by ring
      _ = _ := by rw [hu, one_mul]
  simp only [originalWireUnitDilation_reads_YMark, originalOldPuSurfaceScalar_reads_Y,
    map_add, map_mul, originalOldPuDilation_WireGround, originalOldPuNativeDilation_reads_A,
    originalOldPuNativeDilation_read, originalOldPuBaseDilation_V, originalOldPuBaseDilation_S, map_pow]
  let v := oldUBaseToPu K (oldUV K)
  let a := oldUPrincipalRead K (oldUA K)
  let b := oldUBaseToPu K (oldUS K)
  change (u'*v)*(t^4*a) + t^3*b = t^3*(v*a+b)
  calc
    _ = (u'*t^4)*(v*a) + t^3*b := by ring
    _ = _ := by rw [hp]; ring

#print axioms originalOldPuNativeDilation_reads_WireX
#print axioms originalOldPuNativeDilation_reads_WireY
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
