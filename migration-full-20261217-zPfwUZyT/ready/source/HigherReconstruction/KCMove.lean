import HigherReconstruction.KCBridge

/-!
Transport of a fixed Booth presentation along the actual degree-zero
isomorphism. Neither its dg functor, its strict arrow nor the source
zigzag is changed. The right square follows from the mixed differential.
-/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HHPrimitive.COS
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4300
variable {k : Type u} [Field k] {O U : Type v} {C : Cat.{u} O} {D : Cat.{u} U}

theorem Iso.transport_comp {X Y Z : O} (a : C.Iso X Y 0) (b : C.Iso Y Z 0)
    (i : ℤ) (x : C.W X X i) :
    (a.comp b (zero_add 0)).transport i x = b.transport i (a.transport i x) := by
  apply Subtype.ext
  change C.mul (C.mul (C.mul b.inv a.inv) x.val) (C.mul a.hom b.hom) =
    C.mul (C.mul b.inv (C.mul (C.mul a.inv x.val) a.hom)) b.hom
  simp only [C.assoc]

namespace DG.Presentation
variable [Enriched k C] [Enriched k D] {f : O → U} {F : Functor C D f} {Q : O}
  {A : DG k C} {L : DG k D} {R S : AlgebraDG k} {b : Booth R S}
  {M N : U} (r : Presentation b A L F Q M) (e : D.Iso M N 0)

def move : Presentation b A L F Q N where
  generator := r.generator
  arrow := r.arrow
  source := r.source
  iso := r.iso.comp e (zero_add 0)
  target := Interval.across L e r.target
  square i x := by
    rw [Iso.transport_comp,r.square,Interval.across_H]

theorem move_arrow : (r.move e).arrow = r.arrow := rfl
theorem move_source : (r.move e).source = r.source := rfl

theorem move_target (i : ℤ) (x : H S i) :
    e.transport i (L.cohom M M i (r.target.equiv i x)) =
      L.cohom N N i ((r.move e).target.equiv i x) :=
  Interval.across_H L e r.target i x

theorem move_action (p : PeriodUnit S (-2)) :
    ((r.move e).action p).arrow = (r.action p).arrow := rfl

#print axioms move
#print axioms move_target
#print axioms move_action
end DG.Presentation
end HigherReconstruction.Periodic.Cat
