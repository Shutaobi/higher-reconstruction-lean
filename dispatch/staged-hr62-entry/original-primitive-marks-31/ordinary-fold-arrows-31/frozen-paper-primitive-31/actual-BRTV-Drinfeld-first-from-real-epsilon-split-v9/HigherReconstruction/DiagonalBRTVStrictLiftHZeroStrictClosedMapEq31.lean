import HigherReconstruction.DiagonalBRTVTableHomLiftStrictHZero31
import HigherReconstruction.DiagonalBRTVOriginalTableClosedZeroCategoryGlue31

/-! Compose with the actual strictly represented zero functor
while the labels, representation, and fields are abstract.
The conclusion uses explicit object labels, not inferred
projections of nested native H⁰ functors. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
open DiagonalClasses (onH)
universe u v w a b
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v+1,w} k S}
variable {C : Type a} [CategoryTheory.Category.{b} C]

theorem strictLiftHZero_comp_strictClosed_map_eq31
    (J : Table.StrictConeFunctor31 (liftTable L) M (fun X : S => X)) (o : C → S)
    (r : ∀ {X Y : C}, (X ⟶ Y) → L.ZMap (o X) (o Y) 0)
    (h0 : ∀ X : C, r (𝟙 X) = ⟨L.id (o X),L.closed (o X)⟩)
    (h1 : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      r (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (r g) (r f))
    {X Y : C} (f : X ⟶ Y) (x : (liftTable L).Hom (o X) (o Y) 0)
    (e : liftHZeroEquiv31 L (o X) (o Y) (Table.degreeZero (r f)) = x) :
    (L.originalFunctor_of_strictClosedZero31 o r h0 h1 ⋙
        (liftTableHZeroUp31 L ⋙ strictConeFunctorHZero31 J)).map f =
      (show M.Hom (o X) (o Y) 0 from onH (J.map (o X) (o Y)) 0 x) :=
  congrArg (onH (J.map (o X) (o Y)) 0) e

#print axioms strictLiftHZero_comp_strictClosed_map_eq31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
