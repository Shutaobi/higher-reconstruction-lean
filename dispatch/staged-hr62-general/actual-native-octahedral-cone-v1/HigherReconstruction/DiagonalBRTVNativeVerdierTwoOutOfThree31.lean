import HigherReconstruction.DiagonalBRTVNativeDerivedCompositionRep31
import HigherReconstruction.DiagonalBRTVNativeDerivedConeVerdier31
import HigherReconstruction.DiagonalBRTVNativeConePerfectTwoOutOfThree31

/-! Closure of the actual qPerf denominators under the full composable
first-derived two-out-of-three test, via the simultaneously represented
native pair. This does not assert that the kernel of qPerf is perfect by
definition or assume any external equivalence of targets. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

private theorem perfectConeDerived_on_native31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (perfectConeDerived31 R) ((qAc R).map f) ↔ (perfectCone31 R) f := by
  rw [← nativeDerivedPerfectConeDenom_agrees31]
  exact nativeDerivedPerfectConeDenom_on_native31 f

private theorem perfectDenom_matches31 {A B : BoundedCoh R} {X Y : FirstDerived R}
    {f : X ⟶ Y} {f₀ : A ⟶ B} (e : Arrow.mk f ≅ Arrow.mk ((qAc R).map f₀)) :
    (perfectConeDerived31 R) f ↔ (perfectCone31 R) f₀ :=
  ((perfectConeDerived31 R).arrow_mk_iso_iff e).trans (perfectConeDerived_on_native31 f₀)

theorem nativePerfectConeDerived_comp31 {X Y Z : FirstDerived R} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : (perfectConeDerived31 R) f) (hg : (perfectConeDerived31 R) g) :
    (perfectConeDerived31 R) (f ≫ g) := by
  obtain ⟨c⟩ := nativeDerivedCompositionRep_exists31 f g
  exact (perfectDenom_matches31 c.compArrowIso31).mpr
    (nativePerfectCone_comp31 c.f₀ c.g₀
      ((perfectDenom_matches31 c.leftArrowIso31).mp hf)
      ((perfectDenom_matches31 c.rightArrowIso31).mp hg))

theorem nativePerfectConeDerived_of_left_comp31 {X Y Z : FirstDerived R} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : (perfectConeDerived31 R) f) (hfg : (perfectConeDerived31 R) (f ≫ g)) :
    (perfectConeDerived31 R) g := by
  obtain ⟨c⟩ := nativeDerivedCompositionRep_exists31 f g
  exact (perfectDenom_matches31 c.rightArrowIso31).mpr
    (nativePerfectCone_of_left_comp31 c.f₀ c.g₀
      ((perfectDenom_matches31 c.leftArrowIso31).mp hf)
      ((perfectDenom_matches31 c.compArrowIso31).mp hfg))

theorem nativePerfectConeDerived_of_comp_right31 {X Y Z : FirstDerived R} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : (perfectConeDerived31 R) (f ≫ g)) (hg : (perfectConeDerived31 R) g) :
    (perfectConeDerived31 R) f := by
  obtain ⟨c⟩ := nativeDerivedCompositionRep_exists31 f g
  exact (perfectDenom_matches31 c.leftArrowIso31).mpr
    (nativePerfectCone_of_comp_right31 c.f₀ c.g₀
      ((perfectDenom_matches31 c.compArrowIso31).mp hfg)
      ((perfectDenom_matches31 c.rightArrowIso31).mp hg))

#print axioms nativePerfectConeDerived_comp31
#print axioms nativePerfectConeDerived_of_left_comp31
#print axioms nativePerfectConeDerived_of_comp_right31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
