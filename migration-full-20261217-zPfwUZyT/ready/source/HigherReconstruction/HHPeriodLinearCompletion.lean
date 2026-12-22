import HigherReconstruction.HHPeriodLinear

/-!
# Recovering k-linearity on the completed quotient

Naturality recovers the scalar identities on objects of the original
quotient. Every object of its completion is a retract of such an object.
No assumption of linearity of the extending functor is needed.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
open Enriched
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  {X Y Z T Q : O} {q : Functor C V id} {F : Functor C D f} {G : Functor V D f}
variable {I : Type z} {K : Cat.{u} I} {j : O → I} {ι : Functor V K j}
  {g : I → U} {H : Functor K D g}
variable {k : Type u} [Field k] [Enriched k C] [Enriched k D]

variable [Enriched k V] [Enriched k K]

theorem Extends.scalar (e : Extends ι G H) (a : G.KLinear k) (b : ι.KLinear k)
    (r : k) (X : O) : H.map (r • K.one (j X)) = r • D.one (g (j X)) := by
  have t := e.natural (r • V.one X)
  rw [(ι.linear_iff).mp b,(G.linear_iff).mp a,smul_right,D.mul_one] at t
  have w := congrArg (fun z => D.mul z (e.iso X).inv) t
  simpa only [D.assoc,(e.iso X).left,D.mul_one,smul_left] using w

theorem Extends.linear (e : Extends ι G H) (a : G.KLinear k) (b : ι.KLinear k)
    (c : Completion ι) : H.KLinear k := by
  apply (H.linear_iff).mpr
  intro r A
  obtain ⟨X,i,p,_,_,ip⟩ := c.summands A
  have l : K.mul (K.mul i (r • K.one (j X))) p = r • K.one A := by
    rw [smul_right,K.mul_one,smul_left,ip]
  rw [← l,H.mul,H.mul,e.scalar a b,smul_right,D.mul_one,smul_left,← H.mul,ip,H.one]

theorem Recovery.linear (r : Recovery q ι F) (a : F.KLinear k) (b : q.KLinear k)
    (c : ι.KLinear k) (d : Completion ι) :
    r.descended.KLinear k ∧ r.completed.KLinear k := by
  have l : r.descended.KLinear k := a.descend b r.factors
  exact ⟨l,r.extend.linear l c d⟩

end Cat

end HigherReconstruction.Periodic
