import D5GeoKMW4NativeSpecialization
import D5GeoKMW4ActualProductUniversal
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
Before imposing the native W4 closed-chart equations, base change of the
actual universal four-factor affine ambient gives the same four ratios
over the marked native old v-chart. This is the categorical pushout of
the original ambient ring B4, not just a polynomial model with unnamed
maps.  No Proj carrier or base change of scheme-theoretic image is used.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization

open W4Universal CategoryTheory CategoryTheory.Limits
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

abbrev W4MarkedAmbientPoly := MvPolynomial W4ProjectiveRatio (VChart c i)

local instance w4MarkedAmbientOldAlg : Algebra (OldVChart K) (VChart c i) :=
  (w4OldNative c i).toAlgebra

attribute [local instance] MvPolynomial.algebraMvPolynomial

def w4NativeAmbientBaseChange : B4 K →+* W4MarkedAmbientPoly c i :=
  (MvPolynomial.map (w4OldNative c i)).comp (w4AmbientProductEquiv K).toRingHom

theorem w4NativeAmbientBaseChange_old (a : OldVChart K) :
    w4NativeAmbientBaseChange c i (w4ProductOldBase K a) = MvPolynomial.C (w4OldNative c i a) := by
  change MvPolynomial.map (w4OldNative c i) (w4AmbientProductEquiv K (w4ProductOldBase K a)) = _
  rw [w4AmbientProduct_readOldBase, MvPolynomial.map_C]

theorem w4NativeAmbientBaseChange_ratio (j : W4ProjectiveRatio) :
    w4NativeAmbientBaseChange c i (bVar K (w4FactorLabel j)) = MvPolynomial.X j := by
  have h : w4AmbientProductEquiv K (bVar K (w4FactorLabel j)) = MvPolynomial.X j := by
    cases j
    · exact w4AmbientProduct_readOriginalRatios K .xi1
    · exact w4AmbientProduct_readOriginalRatios K .xi2
    · exact w4AmbientProduct_readOriginalRatios K .xi3
    · exact w4AmbientProduct_readOriginalRatios K .eta4
  change MvPolynomial.map (w4OldNative c i) (w4AmbientProductEquiv K (bVar K (w4FactorLabel j))) = _
  rw [h, MvPolynomial.map_X]

private theorem w4Marked_poly_pushout :
    IsPushout
      (CommRingCat.ofHom (MvPolynomial.C : OldVChart K →+* W4ProductPoly K))
      (CommRingCat.ofHom (w4OldNative c i))
      (CommRingCat.ofHom (MvPolynomial.map (w4OldNative c i) : W4ProductPoly K →+* W4MarkedAmbientPoly c i))
      (CommRingCat.ofHom (MvPolynomial.C : VChart c i →+* W4MarkedAmbientPoly c i)) :=
  CommRingCat.isPushout_of_isPushout (OldVChart K) (W4ProductPoly K) (VChart c i) (W4MarkedAmbientPoly c i)

theorem w4NativeAmbientCategoricalPushout :
    IsPushout (CommRingCat.ofHom (w4ProductOldBase K)) (CommRingCat.ofHom (w4OldNative c i))
      (CommRingCat.ofHom (w4NativeAmbientBaseChange c i))
      (CommRingCat.ofHom (MvPolynomial.C : VChart c i →+* W4MarkedAmbientPoly c i)) := by
  refine (w4Marked_poly_pushout c i).of_iso (Iso.refl _)
    (w4AmbientProductEquiv K).toCommRingCatIso.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change (w4AmbientProductEquiv K).symm (MvPolynomial.C a) = w4ProductOldBase K a
    rw [← w4AmbientProduct_readOldBase K a, RingEquiv.symm_apply_apply]
  · change CommRingCat.ofHom (w4OldNative c i) ≫ 𝟙 _ =
      𝟙 _ ≫ CommRingCat.ofHom (w4OldNative c i)
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change MvPolynomial.map (w4OldNative c i) a =
      MvPolynomial.map (w4OldNative c i) (w4AmbientProductEquiv K ((w4AmbientProductEquiv K).symm a))
    rw [RingEquiv.apply_symm_apply]
  · change CommRingCat.ofHom (MvPolynomial.C : VChart c i →+* W4MarkedAmbientPoly c i) ≫ 𝟙 _ =
      𝟙 _ ≫ CommRingCat.ofHom (MvPolynomial.C : VChart c i →+* W4MarkedAmbientPoly c i)
    exact (Category.comp_id _).trans (Category.id_comp _).symm

#print axioms w4NativeAmbientBaseChange_old
#print axioms w4NativeAmbientBaseChange_ratio
#print axioms w4NativeAmbientCategoricalPushout

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
