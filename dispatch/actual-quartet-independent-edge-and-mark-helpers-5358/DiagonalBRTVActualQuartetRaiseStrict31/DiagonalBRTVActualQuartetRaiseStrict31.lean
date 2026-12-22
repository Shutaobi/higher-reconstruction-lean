import HigherReconstruction.DiagonalBRTVBoundedQuotientTableHomLift31
import HigherReconstruction.DiagonalBRTVStrictMarkedConePush31

/-! Exact strict dg composition and raising of the same Hom maps.
This raises an already formed small strict arrow, not a given
large route or an arbitrary comparison made in cohomology. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open DiagonalTower DiagonalRight
universe u v a b c
variable {k : Type u} [Field k]
variable {S : Type a} {T : Type b} {U : Type c}
variable {L : Table.{u,v,a} k S} {M : Table.{u,v,b} k T} {N : Table.{u,v,c} k U}
variable {F : S → T} {G : T → U}

def strictOfOriginalArrow31 (f : L.Arrow (M.full F)) : Table.StrictConeFunctor31 L M F :=
  ⟨f.f,f.one,f.mul⟩

def strictCompose31 (g : Table.StrictConeFunctor31 M N G) (f : Table.StrictConeFunctor31 L M F) :
    Table.StrictConeFunctor31 L N (G ∘ F) where
  map A B := (g.map (F A) (F B)).comp (f.map A B)
  unit A := by
    change (g.map (F A) (F A)).app 0 ((f.map A A).app 0 (L.id A)) = N.id (G (F A))
    rw [f.unit,g.unit]
  comp := by
    intro A B C p q n e x y
    change (g.map (F A) (F C)).app n ((f.map A C).app n (L.m e x y)) =
      N.m e ((g.map (F B) (F C)).app p ((f.map B C).app p x))
        ((g.map (F A) (F B)).app q ((f.map A B).app q y))
    rw [f.comp,g.comp]

def raiseStrictChain31 {A B : Cochain.{u,v} k} (f : Chain A B) : Chain (liftCochain A) (liftCochain B) where
  app n :=
    { toFun := fun x => ULift.up (f.app n x.down)
      map_add' := fun x y => congrArg ULift.up (map_add (f.app n) x.down y.down)
      map_smul' := fun a x => congrArg ULift.up (map_smul (f.app n) a x.down) }
  comm n x := congrArg ULift.up (f.comm n x.down)

def raiseStrictFunctor31 (f : Table.StrictConeFunctor31 L M F) :
    Table.StrictConeFunctor31 (liftTable L) (liftTable M) F where
  map A B := raiseStrictChain31 (f.map A B)
  unit A := congrArg ULift.up (f.unit A)
  comp e x y := congrArg ULift.up (f.comp e x.down y.down)

theorem raiseStrictFunctor_app31 (f : Table.StrictConeFunctor31 L M F) (A B : S) (n : ℤ)
    (x : ((liftTable L).hom A B).X n) :
    ((raiseStrictFunctor31 f).map A B).app n x = ULift.up ((f.map A B).app n x.down) := rfl

#print axioms strictOfOriginalArrow31
#print axioms strictCompose31
#print axioms raiseStrictChain31
#print axioms raiseStrictFunctor31
#print axioms raiseStrictFunctor_app31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
