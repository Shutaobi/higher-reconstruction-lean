import HigherReconstruction.DiagonalBRTVNativeKbQAcFactor
import Mathlib.CategoryTheory.Localization.Predicate

/-! The actual qAc model is also the weak-equivalence localization of
the actual native bounded homotopy category. The proof uses the quotient
universal property and the original qAc localization, not an assumed
comparison with any Yoneda or singularity category. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
open BoundedCoh (FirstDerived qAc qAcLift qAc_lift_fac quasiIso)
universe u v w

def kbStrictUP (R : Type u) [CommRing R] (D : Type v) [Category.{w} D] :
    Localization.StrictUniversalPropertyFixedTarget (kbToDerived R) (Wb R) D where
  inverts := kbToDerived_inverts R
  lift F hF := qAcLift ((chainToKb R) ⋙ F)
    ((MorphismProperty.IsInvertedBy.map_iff
      (W:=quasiIso R) (F:=chainToKb R) (G:=F)).1 hF)
  fac F hF := by
    apply CategoryTheory.Quotient.lift_unique' (homotopyRel R)
    rw [← Functor.assoc, chainToKb_kbToDerived, qAc_lift_fac]
  uniq F G h := by
    apply Localization.Construction.uniq (W:=quasiIso R) F G
    calc
      _ = (chainToKb R) ⋙ ((kbToDerived R) ⋙ F) := by
        rw [← Functor.assoc, chainToKb_kbToDerived]
      _ = (chainToKb R) ⋙ ((kbToDerived R) ⋙ G) := by rw [h]
      _ = _ := by rw [← Functor.assoc, chainToKb_kbToDerived]

theorem kbToDerived_isLocalization (R : Type u) [CommRing R] :
    (kbToDerived R).IsLocalization (Wb R) :=
  Functor.IsLocalization.mk' (kbToDerived R) (Wb R)
    (kbStrictUP R (FirstDerived R)) (kbStrictUP R (Wb R).Localization)

#print axioms kbStrictUP
#print axioms kbToDerived_isLocalization
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
