import HigherReconstruction.DiagonalBRTVActualWordRightRoofInputs31
import HigherReconstruction.DiagonalBRTVNativeDoubleRoof31

/-! The existing 1595 native map from the actual second ordinary
localization to the actual Word H⁰ category is an equivalence. This
does not identify the separate original S or full SY, and makes no
claim about a dg or Hochschild comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh
open DiagonalTower.NativeRightRoof
open BoundedCoh.NativeDoubleRoof
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "K" => nativePerfectK31 R
local notation "Q" => qAc R ⋙ qPerf31 R
local notation "F" => wordImageAfterPerf31 (R:=R) k

theorem actualWordHZero_qPerf_full_on31 {A B : BoundedCoh R}
    (x : (F).obj ((Q).obj A) ⟶ (F).obj ((Q).obj B)) :
    ∃ f : (Q).obj A ⟶ (Q).obj B, (F).map f = x :=
  actualRightRoof_target_full31 Q F (actualWordHZero_rightRoofCover31 k) x

theorem actualWordHZero_qPerf_faithful_on31 {A B : BoundedCoh R}
    {x y : (Q).obj A ⟶ (Q).obj B} (h : (F).map x = (F).map y) : x=y := by
  have h₁ : TargetRightRoofCover31 Q F := by
    intro X Y f
    exact actualWordHZero_rightRoofCover31 (R:=R) k (A:=X) (B:=Y) f
  have h₂ : TargetRawEqualityDetect31 Q F := by
    intro X Y a b hab
    exact actualWordHZero_rawEqualityDetect31 (R:=R) k (A:=X) (B:=Y) a b hab
  exact actualRightRoof_target_detect31 Q F h₁ h₂
    (actualDoubleRoof_every31 R F h₁ h₂ x) (actualDoubleRoof_every31 R F h₁ h₂ y) h

instance actualWordHZero_qPerf_full31 : (F).Full where
  map_surjective {X Y} x := by
    obtain ⟨A,rfl⟩ := (objects31 R).surjective X
    obtain ⟨B,rfl⟩ := (objects31 R).surjective Y
    exact actualWordHZero_qPerf_full_on31 k (A:=A) (B:=B) x

instance actualWordHZero_qPerf_faithful31 : (F).Faithful where
  map_injective {X Y} := by
    obtain ⟨A,rfl⟩ := (objects31 R).surjective X
    obtain ⟨B,rfl⟩ := (objects31 R).surjective Y
    intro f g h
    exact actualWordHZero_qPerf_faithful_on31 k (A:=A) (B:=B) h

instance actualWordHZero_qPerf_essSurj31 : (F).EssSurj where
  mem_essImage X := ⟨(Q).obj X.model,⟨Iso.refl X⟩⟩

instance actualWordHZero_qPerf_isEquivalence31 : (F).IsEquivalence where

def actualWordHZero_qPerf_equivalence31 : SecondDerived31 R ≌ WordHZeroObj31 k K :=
  (F).asEquivalence

#print axioms actualWordHZero_qPerf_full_on31
#print axioms actualWordHZero_qPerf_faithful_on31
#print axioms actualWordHZero_qPerf_equivalence31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
