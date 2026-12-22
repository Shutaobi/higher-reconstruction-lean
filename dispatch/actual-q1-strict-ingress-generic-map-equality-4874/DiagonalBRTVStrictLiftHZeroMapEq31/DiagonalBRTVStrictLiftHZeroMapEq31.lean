import HigherReconstruction.DiagonalBRTVTableHomLiftStrictHZero31

/-! Read a composite strict projection followed by the literal
Hom-up lift and a strict dg map, at abstract tables and labels.
No reduction of a concrete projective label is needed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
open DiagonalClasses (onH)
universe u v w a b
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v+1,w} k S}
variable {C : Type a} [CategoryTheory.Category.{b} C]

theorem strictLiftHZero_comp_map_eq31
    (J : Table.StrictConeFunctor31 (liftTable L) M (fun X : S => X))
    (P : C ⥤ Table.OriginalHZeroObj31 L) {X Y : C} (f : X ⟶ Y)
    (x : (liftTable L).Hom (P.obj X).val (P.obj Y).val 0)
    (e : liftHZeroEquiv31 L (P.obj X).val (P.obj Y).val (P.map f) = x) :
    (P ⋙ (liftTableHZeroUp31 L ⋙ strictConeFunctorHZero31 J)).map f =
      (show M.Hom (P.obj X).val (P.obj Y).val 0 from onH (J.map (P.obj X).val (P.obj Y).val) 0 x) :=
  congrArg (onH (J.map (P.obj X).val (P.obj Y).val) 0) e

#print axioms strictLiftHZero_comp_map_eq31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
