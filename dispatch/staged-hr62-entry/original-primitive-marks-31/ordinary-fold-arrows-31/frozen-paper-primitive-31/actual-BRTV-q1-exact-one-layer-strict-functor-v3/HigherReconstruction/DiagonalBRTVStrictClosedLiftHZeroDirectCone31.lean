import HigherReconstruction.DiagonalBRTVStrictClosedLiftHZeroDirect31
import HigherReconstruction.DiagonalBRTVTableHomLiftSplitTest31
import HigherReconstruction.DiagonalBRTVMarkedConeClass31

/-! Entire direct-map/actual-cone comparison at abstract fixed label
sets. Lift the actual test and compare to the given strict cycle
before ever instantiating the native projective category. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
open DiagonalClasses (onH onH_cls)
universe u v w a b
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v+1,w} k S}
variable {C : Type a} [CategoryTheory.Category.{b} C]
variable (J : Table.StrictConeFunctor31 (liftTable L) M (fun X : S => X)) (o : C → S)
variable (r : ∀ {X Y : C}, (X ⟶ Y) → L.ZMap (o X) (o Y) 0)
variable (h0 : ∀ X : C, r (𝟙 X) = ⟨L.id (o X),L.closed (o X)⟩)
variable (h1 : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
  r (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (r g) (r f))
variable {X Y : C} {Z : S} (f : X ⟶ Y) (c : L.Test (o X) (o Y) Z)

theorem strictClosedLiftHZeroDirect_testClass31 (e : c.f = r f) :
    (strictClosedLiftHZeroDirect31 J o r h0 h1).map f =
      (show M.Hom (o X) (o Y) 0 from onH (J.map (o X) (o Y)) 0 (Table.degreeZero (upTest31 c).f)) := by
  have eu : liftHZeroEquiv31 L (o X) (o Y) (Table.degreeZero (r f)) =
    Table.degreeZero (upTest31 c).f :=
    (congrArg (fun x : L.ZMap (o X) (o Y) 0 => liftHZeroEquiv31 L (o X) (o Y) (Table.degreeZero x)) e).symm.trans
      (liftHZeroEquiv31_cls L c.f)
  exact congrArg (onH (J.map (o X) (o Y)) 0) eu

theorem strictClosedLiftHZeroDirect_cone31 (e : c.f = r f) (d : Table.SplitConeMatrix31 c) :
    M.ConeOverClass31
      (show M.Hom (o X) (o Y) 0 from (strictClosedLiftHZeroDirect31 J o r h0 h1).map f) Z := by
  let t := J.pushTest (upTest31 c)
  refine ⟨t,?_,(J.pushSplit (upSplitCone31 d)).represents⟩
  exact (onH_cls (J.map (o X) (o Y)) (upTest31 c).f).symm.trans
    (strictClosedLiftHZeroDirect_testClass31 J o r h0 h1 f c e).symm

#print axioms strictClosedLiftHZeroDirect_testClass31
#print axioms strictClosedLiftHZeroDirect_cone31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
