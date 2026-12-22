import HigherReconstruction.DiagonalBRTVStrictClosedLiftHZeroDirectCone31
import HigherReconstruction.DiagonalBRTVExactDrinfeldIngressSplitInvert31

/-! A strict original matrix cone survives the first dg ingress as
a split test. The actual second epsilon then inverts the image
of its same strict numerator class; no localization hypothesis. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
open DiagonalClasses (onH onH_cls)
universe u v w a b t
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v+1,w} k S} {Perfect : S → Prop}
variable {C : Type a} [CategoryTheory.Category.{b} C]
variable (J : Table.StrictConeFunctor31 (liftTable L) M (fun X : S => X))
variable (Q : Table.ExactDrinfeldFreeModel31.{u,v+1,w,t} M Perfect) (o : C → S)
variable (r : ∀ {X Y : C}, (X ⟶ Y) → L.ZMap (o X) (o Y) 0)
variable (h0 : ∀ X : C, r (𝟙 X) = ⟨L.id (o X),L.closed (o X)⟩)
variable (h1 : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
  r (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (r g) (r f))
variable {X Y : C} {Z : S} (f : X ⟶ Y) (c : L.Test (o X) (o Y) Z)

theorem secondDrinfeldStrictDirectClassInvertible31
    (e : c.f = r f) (d : Table.SplitConeMatrix31 c) (hZ : Perfect Z) :
    Q.dg.Invertible (onH (Q.ingress.map (o X) (o Y)) 0
      (show M.Hom (o X) (o Y) 0 from (strictClosedLiftHZeroDirect31 J o r h0 h1).map f)) := by
  let cM := J.pushTest (upTest31 c)
  have em : Table.degreeZero cM.f =
      (show M.Hom (o X) (o Y) 0 from (strictClosedLiftHZeroDirect31 J o r h0 h1).map f) :=
    (onH_cls (J.map (o X) (o Y)) (upTest31 c).f).symm.trans
      (strictClosedLiftHZeroDirect_testClass31 J o r h0 h1 f c e).symm
  rw [← em]
  exact Q.ingressClassInvertibleOfSplit31 cM (J.pushSplit (upSplitCone31 d)) hZ

theorem secondDrinfeldStrictDirectIsIso31
    (e : c.f = r f) (d : Table.SplitConeMatrix31 c) (hZ : Perfect Z) :
    IsIso ((strictClosedLiftHZeroDirect31 J o r h0 h1 ⋙ strictConeFunctorHZero31 Q.ingress).map f) := by
  apply (Table.originalHZero_isIso_iff31 Q.dg _).mpr
  exact secondDrinfeldStrictDirectClassInvertible31 J Q o r h0 h1 f c e d hZ

#print axioms secondDrinfeldStrictDirectClassInvertible31
#print axioms secondDrinfeldStrictDirectIsIso31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
