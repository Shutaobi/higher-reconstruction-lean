import HigherReconstruction.DiagonalBRTVNativeKoszulSecondFunctor31
import Mathlib.CategoryTheory.Localization.Equivalence

/-! On the precise native R and K(P,F) categories the *existing*
second-stage comparison is an equivalence once the named first-stage
restriction equivalence has been realized. There is no extra assumption
about which perfect morphisms or coker arrow this equivalence sends. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian CategoryTheory BoundedCoh
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

theorem nativeKoszulPerfectCone_map_first31 :
    (perfectConeDerived31 R).map (nativeKoszulDerived31 s) =
      nativeKoszulPerfectConeFamily31 s :=
  (perfectCone31 R).map_map (qAc R) (nativeKoszulDerived31 s)

theorem nativeKoszulAfterPerf_isEquivalence_of_first31
    (hfirst : (nativeKoszulDerived31 s).IsEquivalence) :
    (nativeKoszulAfterPerf31 s).IsEquivalence := by
  let D := nativeKoszulDerived31 s
  let W := perfectConeDerived31 R
  let V := nativeKoszulPerfectConeFamily31 s
  let K := qKoszulPerf31 s
  letI : D.IsEquivalence := hfirst
  let E := D.asEquivalence
  letI : W.RespectsIso := MorphismProperty.map_respectsIso (perfectCone31 R) (qAc R)
  let L := D ⋙ K
  have hf : W.map D = V := nativeKoszulPerfectCone_map_first31 s
  have hEq : W.inverseImage E.inverse = V :=
    (W.inverseImage_equivalence_functor_eq_map_inverse E).trans hf
  have hDen : V ≤ W.isoClosure.inverseImage E.inverse := by
    intro X Y f hv
    apply W.le_isoClosure
    change (W.inverseImage E.inverse) f
    exact hEq.symm ▸ hv
  have hInvMap : (W.map D).IsInvertedBy K := by
    rw [hf]
    exact V.Q_inverts
  have hInv : W.IsInvertedBy L := (MorphismProperty.IsInvertedBy.map_iff W D K).mp hInvMap
  have hL : E.symm.functor ⋙ L ≅ K :=
    (Functor.associator E.inverse D K).symm ≪≫
      Functor.isoWhiskerRight E.counitIso K ≪≫ Functor.leftUnitor K
  letI : L.IsLocalization W :=
    Functor.IsLocalization.of_equivalence_source K V L W E.symm hDen hInv hL
  change (Localization.Construction.lift L hInv).IsEquivalence
  exact inferInstanceAs ((Localization.Construction.lift L (Localization.inverts L W)).IsEquivalence)

def nativeKoszulAfterPerf_equiv_of_first31
    (hfirst : (nativeKoszulDerived31 s).IsEquivalence) :
    SecondDerived31 R ≌ nativeKoszulSecondDerived31 s := by
  letI := nativeKoszulAfterPerf_isEquivalence_of_first31 s hfirst
  exact (nativeKoszulAfterPerf31 s).asEquivalence

theorem nativeKoszulAfterPerf_equiv_functor31
    (hfirst : (nativeKoszulDerived31 s).IsEquivalence) :
    (nativeKoszulAfterPerf_equiv_of_first31 s hfirst).functor = nativeKoszulAfterPerf31 s := rfl

#print axioms nativeKoszulPerfectCone_map_first31
#print axioms nativeKoszulAfterPerf_isEquivalence_of_first31
#print axioms nativeKoszulAfterPerf_equiv_of_first31
#print axioms nativeKoszulAfterPerf_equiv_functor31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
