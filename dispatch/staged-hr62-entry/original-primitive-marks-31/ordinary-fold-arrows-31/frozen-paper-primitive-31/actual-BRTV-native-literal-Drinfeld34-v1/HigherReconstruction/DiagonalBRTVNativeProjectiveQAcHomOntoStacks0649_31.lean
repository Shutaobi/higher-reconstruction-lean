import HigherReconstruction.DiagonalBRTVNativeDerivedPerfectConesOfProjectiveMaps31
import HigherReconstruction.DiagonalBRTVNativeDerivedConeCommonSquare31
import HigherReconstruction.DiagonalBRTVNativeKbTrueLeftCalculus31

/-! The exact published local input is Stacks Project Lemma 13.19.6(1),
Tag 0649 (https://stacks.math.columbia.edu/tag/0649): a map from a
bounded-above termwise-projective complex lifts along a quasi-isomorphism
up to chain homotopy. In the native statement P is bounded, its terms
are projective R-modules, and W and K are the given bounded R-complexes.
The lift and homotopy use the same finite modules, with no change of
category. Tag 064B is a Hom corollary; we do not import an abstract
derived category and assume it is the native qAc. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain)
open NativeHomotopy (NativeHomotopic qAc_eq_of_nativeHomotopy)
universe u

def NativeBoundedProjectiveLiftStacks0649_31 (R : Type u) [CommRing R] : Prop :=
  ∀ {P A B : BoundedCoh R}, NativeBoundedProjective31 P →
    ∀ (s : A ⟶ B), (quasiIso R) s → ∀ (g : P ⟶ B),
      ∃ f : P ⟶ A, NativeHomotopic (A:=P) (B:=B)
        (show Chain P.cochain B.cochain from f ≫ s)
        (show Chain P.cochain B.cochain from g)

theorem nativeBoundedProjectiveQAcHomOnto_of_Stacks0649_31
    {R : Type u} [CommRing R] (hNamed : NativeBoundedProjectiveLiftStacks0649_31 R) :
    NativeBoundedProjectiveQAcHomOnto31 R := by
  intro P A hP x
  obtain ⟨B,g,s,hs,e⟩ := NativeLeftRoof31.every_arrow_has_native_left_roof x
  obtain ⟨f,hf⟩ := hNamed hP s hs g
  have hq : (qAc R).map (f ≫ s) = (qAc R).map g := qAc_eq_of_nativeHomotopy hf
  letI : IsIso ((qAc R).map s) := qAc_inverts s hs
  refine ⟨f,(cancel_mono ((qAc R).map s)).mp ?_⟩
  exact ((qAc R).map_comp f s).symm.trans (hq.trans e.symm)

#print axioms NativeBoundedProjectiveLiftStacks0649_31
#print axioms nativeBoundedProjectiveQAcHomOnto_of_Stacks0649_31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
