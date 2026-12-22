import HigherReconstruction.DiagonalBRTVCWOmegaCupOrdinaryHZero31
import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocHZero31
import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstLocalization

/-! The actual H⁰ category of the native full singular Yoneda
complex, with original Θ functor on actual bounded complexes.
Objects are only tagged to avoid the ordinary-category instance;
their underlying cochain complexes are unchanged. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory
open DiagonalTower (Chain)
open DiagonalClasses (H onH)
open BoundedSingularHom (cochain)
open BoundedSingularPre (preFullChain)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

structure ActualSYHZeroObj31 (k R : Type u) [CommRing R] where
  native : BoundedCoh R

instance actualSYHZeroCategory31 : Category.{u} (ActualSYHZeroObj31 k R) where
  Hom A B := H (cochain k A.native B.native) 0
  id A := boundedThetaHZero31 k (Chain.id A.native.cochain)
  comp f g := boundedCupHZero31 k f g
  id_comp f := boundedCupHZero_preUnit31 k f
  comp_id f := boundedCupHZero_postUnit31 k f
  assoc f g h := boundedCupHZero_assoc31 k f g h

def nativeThetaHZeroFunctor31 : BoundedCoh R ⥤ ActualSYHZeroObj31 k R where
  obj A := ⟨A⟩
  map {A B} f := boundedThetaHZero31 k (show Chain A.cochain B.cochain from f)
  map_id _ := rfl
  map_comp {A B C} f g :=
    (boundedCupHZero_theta_comp31 k
      (show Chain A.cochain B.cochain from f) (show Chain B.cochain C.cochain from g)).symm

theorem nativeThetaHZero_map31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (nativeThetaHZeroFunctor31 k).map f = boundedThetaHZero31 k (show Chain A.cochain B.cochain from f) :=
  rfl

theorem nativeThetaHZero_pre31 {A B : BoundedCoh R} (f : A ⟶ B) (T : BoundedCoh R)
    (g : H (cochain k B T) 0) :
    (nativeThetaHZeroFunctor31 k).map f ≫
      (g : (nativeThetaHZeroFunctor31 k).obj B ⟶ ActualSYHZeroObj31.mk T) =
    onH (preFullChain k (A:=A) (B:=B) (C:=T) (show Chain A.cochain B.cochain from f)) 0 g :=
  boundedCupHZero_preTheta31 k (show Chain A.cochain B.cochain from f) g

#print axioms actualSYHZeroCategory31
#print axioms nativeThetaHZeroFunctor31
#print axioms nativeThetaHZero_map31
#print axioms nativeThetaHZero_pre31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
