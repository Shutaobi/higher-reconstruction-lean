import HigherReconstruction.DiagonalBRTVOrdinaryBoxedHZeroMaps31
import HigherReconstruction.DiagonalBRTVTableHomLiftStrictHZero31

/-! Three genuine strict dg maps after one Hom-universe lift. Box
their ordinary closed map once, at generic fixed object and Hom
carriers, before any native quotient model is specialized. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
open DiagonalClasses (onH)
universe u v w t a
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {C : Type a} [_root_.CategoryTheory.Category C]
variable {L : Table.{u,v,w} k S} {M N : Table.{u,v+1,w} k S}
variable {P : Table.{u,v+1,t} k T} {p : S → T}
variable (J₁ : Table.StrictConeFunctor31 (liftTable L) M (fun X : S => X))
variable (J₂ : Table.StrictConeFunctor31 M N (fun X : S => X))
variable (J₃ : Table.StrictConeFunctor31 N P p)
variable (o : C → S)
variable (r : ∀ {X Y : C}, (X ⟶ Y) → L.ZMap (o X) (o Y) 0)
variable (h0 : ∀ X : C, r (𝟙 X) = ⟨L.id (o X),L.closed (o X)⟩)
variable (h1 : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
  r (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (r g) (r f))

def strictClosedLiftHZeroTripleBox31 : BoxedHZeroMaps31 P (fun X => p (o X)) where
  map {X Y} f := onH (J₃.map (o X) (o Y)) 0 (onH (J₂.map (o X) (o Y)) 0
    (onH (J₁.map (o X) (o Y)) 0 (liftHZeroEquiv31 L (o X) (o Y) (Table.degreeZero (r f)))))
  one A := (L.originalFunctor_of_strictClosedZero31 o r h0 h1 ⋙
    ((liftTableHZeroUp31 L ⋙ strictConeFunctorHZero31 J₁) ⋙
      (strictConeFunctorHZero31 J₂ ⋙ strictConeFunctorHZero31 J₃))).map_id A
  mul f g := (L.originalFunctor_of_strictClosedZero31 o r h0 h1 ⋙
    ((liftTableHZeroUp31 L ⋙ strictConeFunctorHZero31 J₁) ⋙
      (strictConeFunctorHZero31 J₂ ⋙ strictConeFunctorHZero31 J₃))).map_comp f g

theorem strictClosedLiftHZeroTripleBox_eq31 :
    (strictClosedLiftHZeroTripleBox31 (J₁:=J₁) (J₂:=J₂) (J₃:=J₃)
      (o:=o) (r:=r) (h0:=h0) (h1:=h1)).toFunctor =
      L.originalFunctor_of_strictClosedZero31 o r h0 h1 ⋙
        ((liftTableHZeroUp31 L ⋙ strictConeFunctorHZero31 J₁) ⋙
          (strictConeFunctorHZero31 J₂ ⋙ strictConeFunctorHZero31 J₃)) := rfl

#print axioms strictClosedLiftHZeroTripleBox31
#print axioms strictClosedLiftHZeroTripleBox_eq31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
