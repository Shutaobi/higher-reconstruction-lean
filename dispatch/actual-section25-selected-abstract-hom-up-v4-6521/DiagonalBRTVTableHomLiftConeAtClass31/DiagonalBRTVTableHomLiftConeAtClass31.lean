import HigherReconstruction.DiagonalBRTVTableHomLiftRawClassCone31

/-! Apply the verified Hom-up cone transport to one explicitly typed
ordinary class, at the abstract identity functor. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {O : Type w} {T : Table.{u,v,w} k O}

theorem liftHZero_coneOverClassAt31
    {A B Z : O} (x : T.Hom A B 0)
    (hx : T.ConeOverClass31 (X:=A) (Y:=B) x Z) :
    (liftTable T).ConeOverClass31 (X:=A) (Y:=B) (liftHZeroEquiv31 T A B x) Z := by
  let D := Table.OriginalHZeroObj31 T
  let x' : (⟨A⟩ : D) ⟶ ⟨B⟩ := x
  exact liftHZero_comp_coneOverClass31 (T:=T) (𝟭 D) x' hx

#print axioms liftHZero_coneOverClassAt31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
