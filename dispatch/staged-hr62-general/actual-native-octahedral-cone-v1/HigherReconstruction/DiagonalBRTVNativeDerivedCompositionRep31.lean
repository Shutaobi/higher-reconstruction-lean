import HigherReconstruction.DiagonalBRTVNativeLeftRoof31

/-! Composable arrows in the same first localization have a common
native composable representative. The common middle label is obtained
from the same literal homotopy pushout, not chosen through a different
derived category or by separately comparing the two arrow objects. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain)
open NativeLeftRoof31 (objects every_arrow_has_native_left_roof)
open NativePushout31 (pushout31 pushInA31 pushInB31 pushInB_quasi31 pushout_qAc_square31)
universe u
variable {R : Type u} [CommRing R]

structure NativeDerivedCompositionRep31 {X Y Z : FirstDerived R} (f : X ⟶ Y) (g : Y ⟶ Z) where
  A : BoundedCoh R
  B : BoundedCoh R
  C : BoundedCoh R
  f₀ : A ⟶ B
  g₀ : B ⟶ C
  iX : X ≅ (qAc R).obj A
  iY : Y ≅ (qAc R).obj B
  iZ : Z ≅ (qAc R).obj C
  leftSquare : f ≫ iY.hom = iX.hom ≫ (qAc R).map f₀
  rightSquare : g ≫ iZ.hom = iY.hom ≫ (qAc R).map g₀

theorem nativeDerivedCompositionRep_exists31 {X Y Z : FirstDerived R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (NativeDerivedCompositionRep31 f g) := by
  obtain ⟨A,rfl⟩ := (objects R).surjective X
  obtain ⟨B,rfl⟩ := (objects R).surjective Y
  obtain ⟨C,rfl⟩ := (objects R).surjective Z
  obtain ⟨U,a,s,hs,hf⟩ := every_arrow_has_native_left_roof (A:=A) (B:=B) f
  obtain ⟨V,b,t,ht,hg⟩ := every_arrow_has_native_left_roof (A:=B) (B:=C) g
  let S : Chain B.cochain U.cochain := s
  let B' : Chain B.cochain V.cochain := b
  let P := pushout31 S B'
  let jU : U ⟶ P := pushInA31 S B'
  let jV : V ⟶ P := pushInB31 S B'
  have hJV : (quasiIso R) jV := pushInB_quasi31 S B' hs
  have hsquare : (qAc R).map b ≫ (qAc R).map jV =
      (qAc R).map s ≫ (qAc R).map jU := pushout_qAc_square31 S B'
  letI : IsIso ((qAc R).map s) := qAc_inverts s hs
  letI : IsIso ((qAc R).map t) := qAc_inverts t ht
  letI : IsIso ((qAc R).map jV) := qAc_inverts jV hJV
  refine ⟨⟨A,U,P,a,jU,Iso.refl _,asIso ((qAc R).map s),
    (asIso ((qAc R).map t)) ≪≫ (asIso ((qAc R).map jV)),?_,?_⟩⟩
  · change f ≫ (qAc R).map s = 𝟙 ((qAc R).obj A) ≫ (qAc R).map a
    rw [Category.id_comp,hf]
  · change g ≫ ((qAc R).map t ≫ (qAc R).map jV) = (qAc R).map s ≫ (qAc R).map jU
    rw [← Category.assoc,hg,hsquare]

namespace NativeDerivedCompositionRep31
variable {X Y Z : FirstDerived R} {f : X ⟶ Y} {g : Y ⟶ Z}
variable (c : NativeDerivedCompositionRep31 f g)

def leftArrowIso31 : Arrow.mk f ≅ Arrow.mk ((qAc R).map c.f₀) :=
  Arrow.isoMk' f ((qAc R).map c.f₀) c.iX c.iY c.leftSquare.symm

def rightArrowIso31 : Arrow.mk g ≅ Arrow.mk ((qAc R).map c.g₀) :=
  Arrow.isoMk' g ((qAc R).map c.g₀) c.iY c.iZ c.rightSquare.symm

def compArrowIso31 : Arrow.mk (f ≫ g) ≅ Arrow.mk ((qAc R).map (c.f₀ ≫ c.g₀)) :=
  Arrow.isoMk' (f ≫ g) ((qAc R).map (c.f₀ ≫ c.g₀)) c.iX c.iZ (by
    calc
      c.iX.hom ≫ (qAc R).map (c.f₀ ≫ c.g₀) =
          (c.iX.hom ≫ (qAc R).map c.f₀) ≫ (qAc R).map c.g₀ := by
        rw [Functor.map_comp,Category.assoc]
      _ = f ≫ (c.iY.hom ≫ (qAc R).map c.g₀) := by rw [← c.leftSquare,Category.assoc]
      _ = (f ≫ g) ≫ c.iZ.hom := by rw [← c.rightSquare,Category.assoc])
end NativeDerivedCompositionRep31

#print axioms nativeDerivedCompositionRep_exists31
#print axioms NativeDerivedCompositionRep31.compArrowIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
