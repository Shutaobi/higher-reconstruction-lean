import D5GeoKMUniversalSixthActualPolynomial

/-! Unit dilation on the literal old reciprocal KM polynomial carrier. The exact localization denominator Pu*H is fixed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

def originalOldPuDilationWeight (s : Kˣ) : OldUParam → K
  | .v => ((s⁻¹ : Kˣ) : K)
  | .z => (s : K) ^ 2
  | .root _ => (s : K)

def originalOldPuBaseDilation (s : Kˣ) : OldUBase K →+* OldUBase K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun a => MvPolynomial.C (originalOldPuDilationWeight K s a) * MvPolynomial.X a)

theorem originalOldPuBaseDilation_C (s : Kˣ) (k : K) :
    originalOldPuBaseDilation K s (MvPolynomial.C k) = MvPolynomial.C k :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem originalOldPuBaseDilation_X (s : Kˣ) (a : OldUParam) :
    originalOldPuBaseDilation K s (MvPolynomial.X a) =
      MvPolynomial.C (originalOldPuDilationWeight K s a) * MvPolynomial.X a :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem originalOldPuBaseDilation_V (s : Kˣ) :
    originalOldPuBaseDilation K s (oldUV K) =
      MvPolynomial.C ((s⁻¹ : Kˣ) : K) * oldUV K :=
  originalOldPuBaseDilation_X K s .v

theorem originalOldPuBaseDilation_Z (s : Kˣ) :
    originalOldPuBaseDilation K s (oldUZ K) =
      MvPolynomial.C ((s : K)^2) * oldUZ K :=
  originalOldPuBaseDilation_X K s .z

theorem originalOldPuBaseDilation_root (s : Kˣ) (j : Fin 5) :
    originalOldPuBaseDilation K s (oldURoot K j) =
      MvPolynomial.C (s : K) * oldURoot K j :=
  originalOldPuBaseDilation_X K s (.root j)

private theorem originalOldPuDilationWeight_cancel (s : Kˣ) (a : OldUParam) :
    originalOldPuDilationWeight K s a * originalOldPuDilationWeight K s⁻¹ a = 1 := by
  cases a with
  | v => simp [originalOldPuDilationWeight]
  | z => exact (mul_pow (s : K) ((s⁻¹ : Kˣ) : K) 2).symm.trans (by simp)
  | root j => simp [originalOldPuDilationWeight]

private theorem originalOldPuBaseDilation_cancel (s : Kˣ) :
    (originalOldPuBaseDilation K s⁻¹).comp (originalOldPuBaseDilation K s) =
      RingHom.id (OldUBase K) := by
  apply MvPolynomial.ringHom_ext
  · intro k
    simp only [RingHom.comp_apply, RingHom.id_apply, originalOldPuBaseDilation_C]
  · intro a
    simp only [RingHom.comp_apply, RingHom.id_apply, originalOldPuBaseDilation_X, map_mul,
      originalOldPuBaseDilation_C]
    rw [← mul_assoc, ← map_mul, originalOldPuDilationWeight_cancel, map_one, one_mul]

def originalOldPuBaseUnitDilation (s : Kˣ) : OldUBase K ≃+* OldUBase K where
  toFun := originalOldPuBaseDilation K s
  invFun := originalOldPuBaseDilation K s⁻¹
  left_inv a := DFunLike.congr_fun (originalOldPuBaseDilation_cancel K s) a
  right_inv a := by
    simpa only [inv_inv] using DFunLike.congr_fun (originalOldPuBaseDilation_cancel K s⁻¹) a
  map_mul' := (originalOldPuBaseDilation K s).map_mul
  map_add' := (originalOldPuBaseDilation K s).map_add

theorem originalOldPuBaseDilation_lambda (s : Kˣ) (j : Fin 5) :
    originalOldPuBaseDilation K s (oldULambda K j) = oldULambda K j := by
  have h : (MvPolynomial.C (s : K) : OldUBase K) *
      MvPolynomial.C ((s⁻¹ : Kˣ) : K) = 1 := by
    rw [← map_mul]
    simp
  unfold oldULambda
  rw [map_add, map_one, map_mul, originalOldPuBaseDilation_root, originalOldPuBaseDilation_V]
  calc
    _ = 1 + (MvPolynomial.C (s : K) * MvPolynomial.C ((s⁻¹ : Kˣ) : K)) *
        (oldURoot K j * oldUV K) := by ac_rfl
    _ = _ := by rw [h, one_mul]

theorem originalOldPuBaseDilation_H (s : Kˣ) :
    originalOldPuBaseDilation K s (oldUH K) = oldUH K := by
  have hK : ((s⁻¹ : Kˣ) : K)^2 * (s : K)^2 = 1 := by
    rw [← mul_pow]
    simp
  have h : (MvPolynomial.C ((s⁻¹ : Kˣ) : K) : OldUBase K)^2 *
      MvPolynomial.C ((s : K)^2) = 1 := by
    rw [← map_pow, ← map_mul, hK, map_one]
  unfold oldUH
  rw [map_add, map_one, map_mul, map_pow, originalOldPuBaseDilation_V,
    originalOldPuBaseDilation_Z, mul_pow]
  calc
    _ = 1 + (MvPolynomial.C ((s⁻¹ : Kˣ) : K)^2 * MvPolynomial.C ((s : K)^2)) *
        (oldUV K ^ 2 * oldUZ K) := by ac_rfl
    _ = _ := by rw [h, one_mul]

theorem originalOldPuBaseDilation_PuH (s : Kˣ) :
    originalOldPuBaseDilation K s (oldUPu K * oldUH K) = oldUPu K * oldUH K := by
  simp only [map_mul, originalOldPuBaseDilation_H, oldUPu, map_prod,
    originalOldPuBaseDilation_lambda]

#print axioms originalOldPuBaseUnitDilation
#print axioms originalOldPuBaseDilation_V
#print axioms originalOldPuBaseDilation_Z
#print axioms originalOldPuBaseDilation_root
#print axioms originalOldPuBaseDilation_PuH
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
