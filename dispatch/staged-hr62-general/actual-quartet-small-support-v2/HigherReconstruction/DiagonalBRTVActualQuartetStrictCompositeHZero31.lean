import HigherReconstruction.DiagonalBRTVActualQuartetHZeroCompChangingLabels31
import HigherReconstruction.DiagonalBRTVActualQuartetRaiseStrict31

/-! The H⁰ composition law of the very same strict composite, with
unrelated actual intermediate labels kept abstract during elaboration. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v a b c
variable {k : Type u} [Field k] {S : Type a} {T : Type b} {U : Type c}
variable {L : Table.{u,v,a} k S} {M : Table.{u,v,b} k T} {N : Table.{u,v,c} k U}
variable {F : S → T} {G : T → U}

def quartetStrictCompositeHZero31 (f : Table.StrictConeFunctor31 L M F)
    (g : Table.StrictConeFunctor31 M N G) :
    strictConeFunctorHZero31 f ⋙ strictConeFunctorHZero31 g ≅
      strictConeFunctorHZero31 (strictCompose31 g f) :=
  strictHZeroCompLabelled31 f g (strictCompose31 g f) (fun _ _ _ _ => rfl)

#print axioms quartetStrictCompositeHZero31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
