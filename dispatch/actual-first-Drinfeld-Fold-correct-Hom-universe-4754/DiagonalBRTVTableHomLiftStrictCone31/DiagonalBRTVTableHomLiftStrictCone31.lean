import HigherReconstruction.DiagonalBRTVBoundedQuotientTableHomLift31
import HigherReconstruction.DiagonalBRTVStrictMarkedConePush31

/-! Raise the homogeneous Hom universe of a genuine strict dg
functor without changing its labels, generators or operations. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open DiagonalTower (Cochain Chain)
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T} {G : S → T}

private def strictConeLiftChain31 {C D : Cochain.{u,v} k} (f : Chain C D) :
    Chain (liftCochain C) (liftCochain D) where
  app n :=
    { toFun := fun x => ULift.up (f.app n x.down)
      map_add' := fun x y => congrArg ULift.up ((f.app n).map_add x.down y.down)
      map_smul' := fun a x => congrArg ULift.up ((f.app n).map_smul a x.down) }
  comm n x := congrArg ULift.up (f.comm n x.down)

def strictConeHomLift31 (f : Table.StrictConeFunctor31 L M G) :
    Table.StrictConeFunctor31 (liftTable L) (liftTable M) G where
  map A B := strictConeLiftChain31 (f.map A B)
  unit A := congrArg ULift.up (f.unit A)
  comp e x y := congrArg ULift.up (f.comp e x.down y.down)

theorem strictConeHomLift_app31 (f : Table.StrictConeFunctor31 L M G) (A B : S)
    (n : ℤ) (x : (L.hom A B).X n) :
    ((strictConeHomLift31 f).map A B).app n (componentEquiv (L.hom A B) n x) =
      componentEquiv (M.hom (G A) (G B)) n ((f.map A B).app n x) := rfl

#print axioms strictConeHomLift31
#print axioms strictConeHomLift_app31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
