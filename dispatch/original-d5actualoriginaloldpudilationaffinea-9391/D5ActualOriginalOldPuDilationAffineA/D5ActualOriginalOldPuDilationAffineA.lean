import D5ActualOriginalOldPuNativeDilation
import D5ActualOriginalOldPuDilationWirePolynomials

/-! Weight four of the actual native A, determined by the old
relation A*H+2(P+VQ)=0 and the checked unit H on precisely D(Pu). -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalOldPuNativeDilation_reads_A (s : Kˣ) :
    originalOldPuNativeDilation K s (oldUPrincipalRead K (oldUA K)) =
      oldUBaseToPu K ((MvPolynomial.C (s : K) : OldUBase K)^4) *
        oldUPrincipalRead K (oldUA K) := by
  let f := originalOldPuNativeDilation K s
  let a := oldUPrincipalRead K (oldUA K)
  let h := oldUBaseToPu K (oldUH K)
  let m := oldUBaseToPu K (2 * (oldUP K + oldUV K * oldUQ K))
  let w := oldUBaseToPu K ((MvPolynomial.C (s : K) : OldUBase K)^4)
  have ha : a*h + m = 0 := by
    have ha' := congrArg (oldUPrincipalRead K) (actual_oldU_rel K)
    rw [map_add, map_mul, map_zero] at ha'
    exact ha'
  have hh : f h = h := by
    change originalOldPuNativeDilation K s (oldUBaseToPu K (oldUH K)) = _
    rw [originalOldPuNativeDilation_read, originalOldPuBaseDilation_H]
  have hm : f m = w*m := by
    change originalOldPuNativeDilation K s (oldUBaseToPu K (2 * (oldUP K + oldUV K * oldUQ K))) = _
    rw [originalOldPuNativeDilation_read, originalOldPuBaseDilation_linearPayload, map_mul]
  have hv : f a*h + w*m = 0 := by
    have hv' := congrArg f ha
    rw [map_add, map_mul, map_zero, hh, hm] at hv'
    exact hv'
  have hs : (w*a)*h + w*m = 0 := by
    rw [mul_assoc, ← mul_add, ha, mul_zero]
  exact (actual_oldU_H_unit_on_universal_Pu K).mul_right_cancel (add_right_cancel (hv.trans hs.symm))

#print axioms originalOldPuNativeDilation_reads_A
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
