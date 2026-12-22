import HigherReconstruction.DiagonalBRTVTableHomLiftRawClassCone31

/-! Work entirely on the actual degree-zero class values, without
introducing a composed category functor before evaluating the lift. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v w t
variable {k : Type u} [Field k] {O : Type w} (T : Table.{u,v,w} k O)

def liftHZeroValue31 {A B : O} (x : T.Hom A B 0) : (liftTable T).Hom A B 0 :=
  liftHZeroEquiv31 T A B x

theorem liftHZeroValue_surjOf31 {A B : O} {D : Type t}
    (f : D → T.Hom A B 0) (h : Function.Surjective f) :
    Function.Surjective (fun x => liftHZeroValue31 T (f x)) :=
  (liftHZeroEquiv31 T A B).surjective.comp h

theorem liftHZeroValue_cone31 {A B Z : O} {x : T.Hom A B 0}
    (h : T.ConeOverClass31 x Z) : (liftTable T).ConeOverClass31 (liftHZeroValue31 T x) Z :=
  liftHZero_comp_coneOverClass31 (T:=T) (𝟭 (Table.OriginalHZeroObj31 T))
    (A:=⟨A⟩) (B:=⟨B⟩) x h

#print axioms liftHZeroValue31
#print axioms liftHZeroValue_surjOf31
#print axioms liftHZeroValue_cone31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
