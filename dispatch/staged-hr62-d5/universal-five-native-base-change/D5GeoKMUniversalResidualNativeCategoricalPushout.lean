import D5GeoKMUniversalResidualNativeTensor
import Mathlib.Algebra.Category.Ring.Constructions

/-! The literal completed base-change square of each residual pivot is a
pushout in CommRingCat. No original-X_c opening assertion is included. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual

open W4Universal W4NativeSpecialization CategoryTheory CategoryTheory.Limits
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r : Fin 5)

local instance nativeAtPushoutCatPivotRing : CommRing (NativePivotAt c i r) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i r)
local instance nativeAtPushoutCatUniversalOldAlg : Algebra (OldVChart K) (EAt K r) :=
  (oldToResidual K r).toAlgebra
local instance nativeAtPushoutCatChartOldAlg : Algebra (OldVChart K) (VChart c i) :=
  (w4OldNative c i).toAlgebra
local instance nativeAtPushoutCatPivotOldAlg : Algebra (OldVChart K) (NativePivotAt c i r) :=
  ((nativeAtCoeff c i r).comp (w4OldNative c i)).toAlgebra

theorem nativeAtIsPushoutCommRingCat :
    IsPushout (CommRingCat.ofHom (oldToResidual K r)) (CommRingCat.ofHom (w4OldNative c i))
      (CommRingCat.ofHom (residualNative c i r)) (CommRingCat.ofHom (nativeAtCoeff c i r)) := by
  refine (CommRingCat.isPushout_tensorProduct (OldVChart K) (EAt K r) (VChart c i)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (nativeTensorAtEquiv c i r).toRingEquiv.toCommRingCatIso
    ?_ ?_ ?_ ?_
  · change CommRingCat.ofHom (oldToResidual K r) ≫ 𝟙 _ =
      𝟙 _ ≫ CommRingCat.ofHom (oldToResidual K r)
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change CommRingCat.ofHom (w4OldNative c i) ≫ 𝟙 _ =
      𝟙 _ ≫ CommRingCat.ofHom (w4OldNative c i)
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact nativeTensorAtEquiv_original_universal c i r a
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact nativeTensorAtEquiv_original_old c i r a

#print axioms nativeAtIsPushoutCommRingCat

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
end
