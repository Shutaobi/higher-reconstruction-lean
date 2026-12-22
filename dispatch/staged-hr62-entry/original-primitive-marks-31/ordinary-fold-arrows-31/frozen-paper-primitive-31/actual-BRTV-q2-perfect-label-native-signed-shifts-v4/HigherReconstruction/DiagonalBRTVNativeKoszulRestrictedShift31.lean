import HigherReconstruction.DiagonalBRTVActualKoszulBoundedShift31
import HigherReconstruction.DiagonalBRTVNativeKoszulDerivedFunctor31
import HigherReconstruction.DiagonalBRTVNativeKRestrictionGraded31

/-! Restriction along the original π sends the actual signed
R-shift to the actual signed K-shift. The underlying maps are the
same degreewise identities; the ε-actions on both sides are zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

theorem nativeKoszulRestrictedShift_d31 (A : BoundedCoh R) (n i : ℤ)
    (x : ((nativeKoszulObj31 s A).nativeKoszulShift31 n).base.cochain.X i) :
    ((nativeKoszulObj31 s A).nativeKoszulShift31 n).base.cochain.d i x =
      (nativeKoszulObj31 s (nativeShift31 A n)).base.cochain.d i x := by
  let e : (i+n)+1 = (i+1)+n := by omega
  change s.π (degreeSign (P k I) n) •
      (show A.cochain.X ((i+1)+n) from
        castComponent (restrictNativeBounded31 s A) e (A.cochain.d (i+n) x)) =
    degreeSign R n • castComponent A e (A.cochain.d (i+n) x)
  rw [restrictNativeCast_apply31,restrictNativeDegreeSign31]

theorem nativeKoszulRestrictedShift_hZero31 (A : BoundedCoh R) (n i : ℤ)
    (x : ((nativeKoszulObj31 s A).nativeKoszulShift31 n).base.cochain.X i) :
    ((nativeKoszulObj31 s A).nativeKoszulShift31 n).action.h i x = 0 := by
  have h : (nativeKoszulObj31 s A).action.h (i+n) = 0 := rfl
  let X := (nativeKoszulObj31 s A).nativeKoszulShift31 n
  have hz : (nativeKoszulObj31 s A).nativeKoszulShiftH31 n i =
      (0 : X.base.cochain.X i →ₗ[P k I] X.base.cochain.X (target i (-1))) := by
    rw [nativeKoszulShiftH31,h,LinearMap.comp_zero,smul_zero]
  change (nativeKoszulObj31 s A).nativeKoszulShiftH31 n i x = 0
  exact (LinearMap.congr_fun hz x).trans (LinearMap.zero_apply x)

def nativeKoszulRestrictedShiftIso31 (A : BoundedCoh R) (n : ℤ) :
    (nativeKoszulObj31 s A).nativeKoszulShift31 n ≅ nativeKoszulObj31 s (nativeShift31 A n) where
  hom := ⟨⟨fun _ => ⟨⟨fun x => x,fun _ _ => rfl⟩,fun _ _ => rfl⟩,
      fun i x => (nativeKoszulRestrictedShift_d31 s A n i x).symm⟩,
    fun i x => nativeKoszulRestrictedShift_hZero31 s A n i x⟩
  inv := ⟨⟨fun _ => ⟨⟨fun x => x,fun _ _ => rfl⟩,fun _ _ => rfl⟩,
      fun i x => nativeKoszulRestrictedShift_d31 s A n i x⟩,
    fun i x => (nativeKoszulRestrictedShift_hZero31 s A n i x).symm⟩
  hom_inv_id := hom_ext31 fun _ _ => rfl
  inv_hom_id := hom_ext31 fun _ _ => rfl

#print axioms nativeKoszulRestrictedShift_d31
#print axioms nativeKoszulRestrictedShift_hZero31
#print axioms nativeKoszulRestrictedShiftIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
