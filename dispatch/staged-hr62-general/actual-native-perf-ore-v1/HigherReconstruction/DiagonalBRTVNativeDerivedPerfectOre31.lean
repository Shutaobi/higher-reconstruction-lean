import HigherReconstruction.DiagonalBRTVNativePerfOreConeEquiv31
import HigherReconstruction.DiagonalBRTVNativeDerivedConeVerdier31
import HigherReconstruction.DiagonalBRTVNativeLeftRoof31

/-! A true left Ore square for the original qPerf denominator family.
The actual bounded homotopy pushout retains its original sign and
its denominator cone; passing to roofs only changes the endpoints
by actual first-derived isomorphisms. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open NativeLeftRoof31 (objects every_arrow_has_native_left_roof)
open NativePushout31 (pushout31 pushInA31 pushInB31 pushout_qAc_square31 perfOreCone_leg_iff31)
open DiagonalTower (Chain)
universe u
variable {R : Type u} [CommRing R]

private theorem actualPerfectOnNative31 {A B : BoundedCoh R} (a : A ⟶ B) :
    (perfectConeDerived31 R) ((qAc R).map a) ↔ (perfectCone31 R) a := by
  rw [← nativeDerivedPerfectConeDenom_agrees31]
  exact nativeDerivedPerfectConeDenom_on_native31 a

theorem nativeDerivedPerfectCone_leftOre31 {X Y Z : FirstDerived R} (s : X ⟶ Y) (f : X ⟶ Z)
    (hs : (perfectConeDerived31 R) s) :
    ∃ (P : FirstDerived R) (jA : Y ⟶ P) (jB : Z ⟶ P), (perfectConeDerived31 R) jB ∧
      f ≫ jB = s ≫ jA := by
  obtain ⟨C,rfl⟩ := (objects R).surjective X
  obtain ⟨A,rfl⟩ := (objects R).surjective Y
  obtain ⟨B,rfl⟩ := (objects R).surjective Z
  obtain ⟨U,s₀,tA,htA,hsq⟩ := every_arrow_has_native_left_roof (A:=C) (B:=A) s
  obtain ⟨V,f₀,tB,htB,hfq⟩ := every_arrow_has_native_left_roof (A:=C) (B:=B) f
  letI : IsIso ((qAc R).map tA) := qAc_inverts tA htA
  letI : IsIso ((qAc R).map tB) := qAc_inverts tB htB
  let e : Arrow.mk s ≅ Arrow.mk ((qAc R).map s₀) :=
    Arrow.isoMk' s ((qAc R).map s₀) (Iso.refl _) (asIso ((qAc R).map tA))
      (by simpa only [Iso.refl_hom, Category.id_comp] using hsq.symm)
  have hs₀ : (perfectCone31 R) s₀ := (actualPerfectOnNative31 s₀).mp
    (((perfectConeDerived31 R).arrow_mk_iso_iff e).mp hs)
  let S : Chain C.cochain U.cochain := s₀
  let F : Chain C.cochain V.cochain := f₀
  let P := pushout31 S F
  let a : U ⟶ P := pushInA31 S F
  let b : V ⟶ P := pushInB31 S F
  have hb : (perfectCone31 R) b := (perfOreCone_leg_iff31 s₀ f₀).mpr hs₀
  let jA := (qAc R).map tA ≫ (qAc R).map a
  let jB := (qAc R).map tB ≫ (qAc R).map b
  let eB : Arrow.mk jB ≅ Arrow.mk ((qAc R).map b) :=
    Arrow.isoMk' jB ((qAc R).map b) (asIso ((qAc R).map tB)) (Iso.refl _) (by
      change jB = jB ≫ 𝟙 ((qAc R).obj P)
      rw [Category.comp_id])
  refine ⟨(qAc R).obj P,jA,jB,((perfectConeDerived31 R).arrow_mk_iso_iff eB).mpr
    ((actualPerfectOnNative31 b).mpr hb),?_⟩
  calc
    f ≫ jB = (f ≫ (qAc R).map tB) ≫ (qAc R).map b := (Category.assoc _ _ _).symm
    _ = (qAc R).map f₀ ≫ (qAc R).map b := by rw [hfq]
    _ = (qAc R).map s₀ ≫ (qAc R).map a := pushout_qAc_square31 S F
    _ = (s ≫ (qAc R).map tA) ≫ (qAc R).map a := by rw [hsq]
    _ = s ≫ jA := Category.assoc _ _ _

#print axioms nativeDerivedPerfectCone_leftOre31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
