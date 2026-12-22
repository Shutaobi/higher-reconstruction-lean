import HigherReconstruction.DiagonalBRTVStrictLiftHZeroStrictClosedMapEq31

/-! A literal one-layer record for the same H⁰ strict ingress.
Its map is stored directly, and the whole functor is definitionally
the usual strict-zero functor followed by Hom-up and the dg map.
This avoids normalizing a native nested .map at use sites. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
open DiagonalClasses (onH)
universe u v w a b
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v+1,w} k S}
variable {C : Type a} [CategoryTheory.Category.{b} C]
variable (J : Table.StrictConeFunctor31 (liftTable L) M (fun X : S => X)) (o : C → S)
variable (r : ∀ {X Y : C}, (X ⟶ Y) → L.ZMap (o X) (o Y) 0)
variable (h0 : ∀ X : C, r (𝟙 X) = ⟨L.id (o X),L.closed (o X)⟩)
variable (h1 : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
  r (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (r g) (r f))

def strictClosedLiftHZeroDirect31 : C ⥤ Table.OriginalHZeroObj31 M where
  obj X := ⟨o X⟩
  map {X Y} f := onH (J.map (o X) (o Y)) 0 (liftHZeroEquiv31 L (o X) (o Y) (Table.degreeZero (r f)))
  map_id X :=
    ((L.originalFunctor_of_strictClosedZero31 o r h0 h1) ⋙
      (liftTableHZeroUp31 L ⋙ strictConeFunctorHZero31 J)).map_id X
  map_comp f g :=
    ((L.originalFunctor_of_strictClosedZero31 o r h0 h1) ⋙
      (liftTableHZeroUp31 L ⋙ strictConeFunctorHZero31 J)).map_comp f g

theorem strictClosedLiftHZeroDirect_eq31 :
    (L.originalFunctor_of_strictClosedZero31 o r h0 h1 ⋙
        (liftTableHZeroUp31 L ⋙ strictConeFunctorHZero31 J)) =
      strictClosedLiftHZeroDirect31 J o r h0 h1 := rfl

#print axioms strictClosedLiftHZeroDirect31
#print axioms strictClosedLiftHZeroDirect_eq31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
