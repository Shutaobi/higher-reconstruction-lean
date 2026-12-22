import HigherReconstruction.DiagonalBRTVNativeVerdierClass31
import HigherReconstruction.DiagonalBRTVCWOmegaActualThetaPerfUniqueness31
import Mathlib.CategoryTheory.Localization.Predicate

/-! Apply an externally supplied standard Verdier comparison to the
specific actual Θ functor. The cone criterion is checked on the
literal native mapping cone, not assumed for all derived arrows.
The named external input is the traditional singular quotient functor,
its finite singular Yoneda equivalence, and the natural compatibility
with the original arity-zero Θ. No fully-faithfulness of our Word or of
our descended Θ is an input to this lemma. The existence of the
external comparison data is not asserted here.

Reference: Chen–Keller–Wang–Wang, arXiv:2109.11278, Prop. 9.1,
Remark 9.2 and Cor. 9.3; there E must be semisimple and R left
Noetherian for the finite form. These hypotheses concern the cited
construction; the transport statement below is category-theoretic. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh
open BoundedSingularHom (CW73FirstDerivedHomInvariant31)
universe u v w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {S : Type v} [Category.{w} S]

theorem qPerf_isLocalization_of_literal_cones31
    (W : MorphismProperty (FirstDerived R)) [W.RespectsIso]
    (hcone : ∀ {A B : BoundedCoh R} (f : A ⟶ B),
      W ((qAc R).map f) ↔ nativePerfectK31 R (chainCone31 f)) :
    (qPerf31 R).IsLocalization W := by
  rw [← perfectConeDerived31_eq_of_native_criterion W @hcone]
  infer_instance

def actualThetaPerf_display_for_CW93_31
    (hCW : CW73FirstDerivedHomInvariant31 k R)
    (P : FirstDerived R ⥤ S) (C : S ≌ ActualSYHZeroObj31 k R)
    (hTheta : (qAc R ⋙ P) ⋙ C.functor ≅ nativeThetaHZeroFunctor31 k) :
    qPerf31 R ⋙ nativeThetaHZeroAfterPerf31 k hCW ≅ P ⋙ C.functor := by
  let A := qPerf31 R ⋙ nativeThetaHZeroAfterPerf31 k hCW
  let B := P ⋙ C.functor
  have e : qAc R ⋙ A ≅ qAc R ⋙ B :=
    (Functor.associator _ _ _).symm ≪≫
      eqToIso (nativeThetaHZero_afterPerf_fac31 k hCW) ≪≫
      hTheta.symm ≪≫ Functor.associator _ _ _
  exact Localization.liftNatIso (qAc R) (quasiIso R) (qAc R ⋙ A) (qAc R ⋙ B) A B e

theorem actualThetaAfterPerf_isEquivalence_of_CW93_31
    (hCW : CW73FirstDerivedHomInvariant31 k R)
    (W : MorphismProperty (FirstDerived R)) [W.RespectsIso]
    (P : FirstDerived R ⥤ S) [P.IsLocalization W]
    (hcone : ∀ {A B : BoundedCoh R} (f : A ⟶ B),
      W ((qAc R).map f) ↔ nativePerfectK31 R (chainCone31 f))
    (C : S ≌ ActualSYHZeroObj31 k R)
    (hTheta : (qAc R ⋙ P) ⋙ C.functor ≅ nativeThetaHZeroFunctor31 k) :
    (nativeThetaHZeroAfterPerf31 k hCW).IsEquivalence := by
  letI : (qPerf31 R).IsLocalization W := qPerf_isLocalization_of_literal_cones31 W @hcone
  letI : (P ⋙ C.functor).IsLocalization W := inferInstance
  exact CategoryTheory.Functor.isEquivalence_of_iso
    (Localization.isoUniqFunctor (qPerf31 R) (P ⋙ C.functor) W
      (nativeThetaHZeroAfterPerf31 k hCW)
      (actualThetaPerf_display_for_CW93_31 k hCW P C hTheta)).symm

#print axioms qPerf_isLocalization_of_literal_cones31
#print axioms actualThetaPerf_display_for_CW93_31
#print axioms actualThetaAfterPerf_isEquivalence_of_CW93_31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
