import HigherReconstruction.DiagonalBRTVBoundedQuotientTableHomLift31
import HigherReconstruction.DiagonalBRTVTest

/-! Forgetting the literal Hom universe lift of a represented Test returns
the same represented dg Yoneda cone. Both comparison directions in Quasi
are computed on the two cone components, not from an H0 equivalence. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open DiagonalTower (Quasi)
open DiagonalTriangle (mappingCone)
universe u v w
variable {k : Type u} [Field k] {O : Type w} {T : Table.{u,v,w} k O} {X Y Z : O}
variable (c : (liftTable T).Test X Y Z)

def downTest31 : T.Test X Y Z where
  f := ⟨c.f.val.down, congrArg ULift.down c.f.property⟩
  i := ⟨c.i.val.down, congrArg ULift.down c.i.property⟩
  h := c.h.down
  dh := congrArg ULift.down c.dh

theorem downTest_represents31 (hc : c.represents) : (downTest31 c).represents := by
  intro W
  constructor
  · intro n y hy
    obtain ⟨z,hz,t,ht⟩ := (hc W).lift n (ULift.up y) (congrArg ULift.up hy)
    refine ⟨(z.1.down,z.2.down), Prod.ext ?_ ?_, t.down, ?_⟩
    · exact congrArg ULift.down (congrArg Prod.fst hz)
    · exact congrArg ULift.down (congrArg Prod.snd hz)
    · exact congrArg ULift.down ht
  · intro n x hx
    rintro ⟨y,hy⟩
    let x' : (mappingCone (Table.post W c.f)).X (n+1) := (ULift.up x.1, ULift.up x.2)
    have h' : (mappingCone (Table.post W c.f)).d (n+1) x' = 0 :=
      Prod.ext (congrArg ULift.up (congrArg Prod.fst hx)) (congrArg ULift.up (congrArg Prod.snd hx))
    obtain ⟨z,hz⟩ := (hc W).detect n x' h' ⟨ULift.up y,congrArg ULift.up hy⟩
    exact ⟨(z.1.down,z.2.down), Prod.ext
      (congrArg ULift.down (congrArg Prod.fst hz)) (congrArg ULift.down (congrArg Prod.snd hz))⟩

#print axioms downTest31
#print axioms downTest_represents31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
