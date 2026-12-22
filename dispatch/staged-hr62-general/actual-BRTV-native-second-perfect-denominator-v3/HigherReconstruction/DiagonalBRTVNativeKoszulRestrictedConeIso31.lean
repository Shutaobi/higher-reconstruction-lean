import HigherReconstruction.DiagonalBRTVActualKoszulCone31
import HigherReconstruction.DiagonalBRTVNativeKoszulDerivedFunctor31

/-! Restriction along the original π on the same native cone is the
literal strict K cone of the restricted arrow. The underlying maps
are the two identity columns; both K actions on the cone are zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalTower BoundedCoh KoszulBounded31 CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {A B : BoundedCoh R} (f : A ⟶ B)
set_option maxRecDepth 4300

theorem nativeKoszulRestrictedCone_hZero31 (i : ℤ)
    (x : (nativeKoszulCone31 (nativeKoszulHom31 s f)).base.cochain.X i) :
    (nativeKoszulCone31 (nativeKoszulHom31 s f)).action.h i x = 0 := by
  change nativeKoszulConeH31 (nativeKoszulHom31 s f) i x = 0
  rw [nativeKoszulConeH_app31]
  apply Prod.ext
  · change ((0 : Homogeneous (restrictNativeBounded31 s B) (restrictNativeBounded31 s B) (-1)) i) x.1 = 0
    exact LinearMap.zero_apply x.1
  · have hz : (nativeKoszulObj31 s A).action.h (i+1) = 0 := rfl
    change (nativeKoszulObj31 s A).nativeKoszulShiftH31 1 i x.2 = 0
    rw [nativeKoszulShiftH31,hz,LinearMap.comp_zero,smul_zero]
    let D := nativeShift31 (restrictNativeBounded31 s A) 1
    change (0 : D.cochain.X i →ₗ[P k I] D.cochain.X (target i (-1))) x.2 = 0
    exact LinearMap.zero_apply x.2

def nativeKoszulRestrictedConeIso31 :
    nativeKoszulCone31 (nativeKoszulHom31 s f) ≅ nativeKoszulObj31 s (chainCone31 f) where
  hom := ⟨⟨fun _ => ⟨⟨fun x => x,fun _ _ => rfl⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩,
    fun i x => by
      change (nativeKoszulCone31 (nativeKoszulHom31 s f)).action.h i x = 0
      exact nativeKoszulRestrictedCone_hZero31 s f i x⟩
  inv := ⟨⟨fun _ => ⟨⟨fun x => x,fun _ _ => rfl⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩,
    fun i x => by
      change 0 = (nativeKoszulCone31 (nativeKoszulHom31 s f)).action.h i x
      exact (nativeKoszulRestrictedCone_hZero31 s f i x).symm⟩
  hom_inv_id := hom_ext31 fun _ _ => rfl
  inv_hom_id := hom_ext31 fun _ _ => rfl

#print axioms nativeKoszulRestrictedCone_hZero31
#print axioms nativeKoszulRestrictedConeIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
