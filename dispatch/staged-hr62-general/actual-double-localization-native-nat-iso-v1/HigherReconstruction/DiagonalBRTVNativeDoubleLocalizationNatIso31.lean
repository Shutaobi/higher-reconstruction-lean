import HigherReconstruction.DiagonalBRTVNativeDoubleLocalizationUniqueness31
import Mathlib.CategoryTheory.Localization.Predicate

/-! The precise two native localizations extend a natural isomorphism
on the original bounded chain arrows. This does not identify
functors just because they have the same labels, and uses the same
quasi and native perfect-cone denominators as the actual quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u v w
variable {R : Type u} [CommRing R] {D : Type v} [Category.{w} D]

def nativeDoubleLocalization_liftNatIso31 (F G : SecondDerived31 R ⥤ D)
    (h : ((qAc R ⋙ qPerf31 R) ⋙ F) ≅ ((qAc R ⋙ qPerf31 R) ⋙ G)) : F ≅ G := by
  let h₀ : (qAc R ⋙ (qPerf31 R ⋙ F)) ≅ (qAc R ⋙ (qPerf31 R ⋙ G)) :=
    (Functor.associator (qAc R) (qPerf31 R) F).symm ≪≫ h ≪≫
      Functor.associator (qAc R) (qPerf31 R) G
  let h₁ : (qPerf31 R ⋙ F) ≅ (qPerf31 R ⋙ G) :=
    Localization.liftNatIso (qAc R) (quasiIso R) _ _ _ _ h₀
  exact Localization.liftNatIso (qPerf31 R) (perfectConeDerived31 R) _ _ F G h₁

theorem nativeDoubleLocalization_liftNatIso_app31 (F G : SecondDerived31 R ⥤ D)
    (h : ((qAc R ⋙ qPerf31 R) ⋙ F) ≅ ((qAc R ⋙ qPerf31 R) ⋙ G)) (A : BoundedCoh R) :
    (nativeDoubleLocalization_liftNatIso31 F G h).hom.app ((qAc R ⋙ qPerf31 R).obj A) =
      h.hom.app A := by
  simp [nativeDoubleLocalization_liftNatIso31]

#print axioms nativeDoubleLocalization_liftNatIso31
#print axioms nativeDoubleLocalization_liftNatIso_app31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
