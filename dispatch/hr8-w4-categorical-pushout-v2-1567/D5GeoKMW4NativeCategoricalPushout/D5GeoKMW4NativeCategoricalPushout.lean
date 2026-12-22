import D5GeoKMW4NativeTensorRing
import Mathlib.Algebra.Category.Ring.Constructions

/-!
The verified native W4 ring identification is the actual pushout in
CommRingCat, with both old geometric arrows fixed, not an abstract
isomorphism of rings. The opposite square is thus a limit square among
affine ring spectra. This does not identify a chart inside the original X_c.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization

open W4Universal CategoryTheory CategoryTheory.Limits
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance w4PushoutCatPivotRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)
local instance w4PushoutCatUniversalOldAlg : Algebra (OldVChart K) (E4 K) :=
  (w4UniversalOldToPivot K).toAlgebra
local instance w4PushoutCatChartOldAlg : Algebra (OldVChart K) (VChart c i) :=
  (w4OldNative c i).toAlgebra
local instance w4PushoutCatPivotOldAlg : Algebra (OldVChart K) (FourthPivot c i) :=
  ((fourthPivotScalar c i).comp (w4OldNative c i)).toAlgebra

theorem w4NativeIsPushoutCommRingCat :
    IsPushout (CommRingCat.ofHom (w4UniversalOldToPivot K)) (CommRingCat.ofHom (w4OldNative c i))
      (CommRingCat.ofHom (w4PivotNative c i)) (CommRingCat.ofHom (fourthPivotScalar c i)) := by
  refine (CommRingCat.isPushout_tensorProduct (OldVChart K) (E4 K) (VChart c i)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (w4NativeTensorEquiv c i).toRingEquiv.toCommRingCatIso
    ?_ ?_ ?_ ?_
  · change CommRingCat.ofHom (w4UniversalOldToPivot K) ≫ 𝟙 _ =
      𝟙 _ ≫ CommRingCat.ofHom (w4UniversalOldToPivot K)
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change CommRingCat.ofHom (w4OldNative c i) ≫ 𝟙 _ =
      𝟙 _ ≫ CommRingCat.ofHom (w4OldNative c i)
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact w4NativeTensorEquiv_original_universal c i a
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact w4NativeTensorEquiv_original_old c i a

#print axioms w4NativeIsPushoutCommRingCat

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
