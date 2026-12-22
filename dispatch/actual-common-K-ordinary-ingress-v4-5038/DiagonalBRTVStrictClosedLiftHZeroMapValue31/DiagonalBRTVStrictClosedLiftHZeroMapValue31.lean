import HigherReconstruction.DiagonalBRTVStrictClosedLiftHZeroDirect31

/-! Keep the all-label ordinary map projection in the generic factory
while the complete source/target and raw strict cycle are still
explicit types. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
open DiagonalClasses (onH)
universe u v w a
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v+1,w} k S}
variable {C : Type a} [CategoryTheory.Category C]
variable (J : Table.StrictConeFunctor31 (liftTable L) M (fun X : S => X)) (o : C → S)
variable (r : ∀ {X Y : C}, (X ⟶ Y) → L.ZMap (o X) (o Y) 0)
variable (h0 : ∀ X : C, r (𝟙 X) = ⟨L.id (o X),L.closed (o X)⟩)
variable (h1 : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
  r (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (r g) (r f))

def strictClosedLiftHZeroMapValue31 {X Y : C} (f : X ⟶ Y) : M.Hom (o X) (o Y) 0 :=
  onH (J.map (o X) (o Y)) 0 (liftHZeroEquiv31 L (o X) (o Y) (Table.degreeZero (r f)))

theorem strictClosedLiftHZeroDirect_mapValue31 {X Y : C} (f : X ⟶ Y) :
    (strictClosedLiftHZeroDirect31 J o r h0 h1).map f =
      strictClosedLiftHZeroMapValue31 J o r f := rfl

#print axioms strictClosedLiftHZeroMapValue31
#print axioms strictClosedLiftHZeroDirect_mapValue31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
