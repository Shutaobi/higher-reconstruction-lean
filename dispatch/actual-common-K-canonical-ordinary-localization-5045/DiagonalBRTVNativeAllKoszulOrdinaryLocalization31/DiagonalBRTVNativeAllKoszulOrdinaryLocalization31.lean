import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryIngress31
import HigherReconstruction.DiagonalBRTVNativeKoszulSecondFunctor31
import Mathlib.CategoryTheory.Localization.Equivalence

/-! The exact ordinary part of the named Drinfeld application on
the *constructed* all-bounded K dg ingress. It is a law for that
ingress at the existing q₁/quasi and q₂/native R perfect-cone
classes. Neither an arbitrary equivalence nor a new comparison
on either side is supplied as data. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700

def nativeAllKoszulOrdinaryAfterFirst31
    (h : (quasi31 F).IsInvertedBy (nativeAllKoszulOrdinaryIngress31 s Q)) :
    derived31 F ⥤ Table.OriginalHZeroObj31 Q.dg :=
  Localization.Construction.lift (nativeAllKoszulOrdinaryIngress31 s Q) h

theorem nativeAllKoszulOrdinaryAfterFirst_fac31
    (h : (quasi31 F).IsInvertedBy (nativeAllKoszulOrdinaryIngress31 s Q)) :
    q31 F ⋙ nativeAllKoszulOrdinaryAfterFirst31 s Q h = nativeAllKoszulOrdinaryIngress31 s Q :=
  Localization.Construction.fac _ _

structure NativeAllKoszulPublishedVerdier31 : Prop where
  acyclic : (quasi31 F).IsInvertedBy (nativeAllKoszulOrdinaryIngress31 s Q)
  perfect : (nativeAllKoszulOrdinaryAfterFirst31 s Q acyclic).IsLocalization
    (nativeKoszulPerfectConeFamily31 s)

def nativeAllKoszulOrdinaryExactEquiv31 (h : NativeAllKoszulPublishedVerdier31 s Q) :
    Table.OriginalHZeroObj31 Q.dg ≌ nativeKoszulSecondDerived31 s := by
  let J := nativeAllKoszulOrdinaryAfterFirst31 s Q h.acyclic
  let W := nativeKoszulPerfectConeFamily31 s
  letI : J.IsLocalization W := h.perfect
  exact Localization.uniq J (qKoszulPerf31 s) W

def nativeAllKoszulOrdinaryExactEquiv_fac31 (h : NativeAllKoszulPublishedVerdier31 s Q) :
    nativeAllKoszulOrdinaryIngress31 s Q ⋙ (nativeAllKoszulOrdinaryExactEquiv31 s Q h).functor ≅
      q31 F ⋙ qKoszulPerf31 s := by
  let J := nativeAllKoszulOrdinaryAfterFirst31 s Q h.acyclic
  let W := nativeKoszulPerfectConeFamily31 s
  let E := nativeAllKoszulOrdinaryExactEquiv31 s Q h
  letI : J.IsLocalization W := h.perfect
  exact Functor.isoWhiskerRight (eqToIso (nativeAllKoszulOrdinaryAfterFirst_fac31 s Q h.acyclic).symm)
      E.functor ≪≫
    Functor.associator (q31 F) J E.functor ≪≫
    Functor.isoWhiskerLeft (q31 F) (Localization.compUniqFunctor J (qKoszulPerf31 s) W)

#print axioms nativeAllKoszulOrdinaryAfterFirst_fac31
#print axioms NativeAllKoszulPublishedVerdier31
#print axioms nativeAllKoszulOrdinaryExactEquiv31
#print axioms nativeAllKoszulOrdinaryExactEquiv_fac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
