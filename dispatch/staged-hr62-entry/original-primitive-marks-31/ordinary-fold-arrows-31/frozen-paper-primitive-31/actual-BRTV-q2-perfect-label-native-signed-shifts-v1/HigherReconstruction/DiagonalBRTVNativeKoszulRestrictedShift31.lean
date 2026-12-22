import HigherReconstruction.DiagonalBRTVActualKoszulBoundedShift31
import HigherReconstruction.DiagonalBRTVNativeKoszulDerivedFunctor31

/-! Restriction along the original π sends the actual signed
R-shift to the actual signed K-shift. The underlying maps are the
same degreewise identities; the ε-actions on both sides are zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

private theorem restrictNativeShiftCast31 (A : BoundedCoh R) {i j : ℤ} (e : i = j)
    (x : (restrictNativeBounded31 s A).cochain.X i) :
    castComponent (restrictNativeBounded31 s A) e x = castComponent A e x := by
  cases e
  rfl

theorem nativeKoszulRestrictedShift_d31 (A : BoundedCoh R) (n i : ℤ)
    (x : ((nativeKoszulObj31 s A).nativeKoszulShift31 n).base.cochain.X i) :
    ((nativeKoszulObj31 s A).nativeKoszulShift31 n).base.cochain.d i x =
      (nativeKoszulObj31 s (nativeShift31 A n)).base.cochain.d i x := by
  let e : (i+n)+1 = (i+1)+n := by omega
  change degreeSign (P k I) n •
      castComponent (restrictNativeBounded31 s A) e (A.cochain.d (i+n) x) =
    degreeSign R n • castComponent A e (A.cochain.d (i+n) x)
  have h := restrictNativeShiftCast31 s A e (A.cochain.d (i+n) x)
  by_cases hn : n % 2 = 0
  · simpa only [degreeSign,hn,if_true,one_smul] using h
  · simpa only [degreeSign,hn,if_false,neg_one_smul] using
      congrArg (fun z : A.cochain.X ((i+1)+n) => -z) h

theorem nativeKoszulRestrictedShift_hZero31 (A : BoundedCoh R) (n i : ℤ)
    (x : ((nativeKoszulObj31 s A).nativeKoszulShift31 n).base.cochain.X i) :
    ((nativeKoszulObj31 s A).nativeKoszulShift31 n).action.h i x = 0 := by
  have h : (nativeKoszulObj31 s A).action.h (i+n) = 0 := rfl
  change (nativeKoszulObj31 s A).nativeKoszulShiftH31 n i x = 0
  rw [nativeKoszulShiftH31,h,LinearMap.comp_zero,smul_zero,LinearMap.zero_apply]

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
