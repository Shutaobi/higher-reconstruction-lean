import HigherReconstruction.DiagonalEnhancementFull
import HigherReconstruction.DiagonalEnhancementAction
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}

/-- A small k-linear enhancement, possibly after size adjustment. -/
structure Category (k : Type u) [Field k] where
  Obj : Type w
  dg : Table.{u,v,w} k Obj

/-- Standard quasi-equivalence: a dg functor, quasi-isomorphisms on
all Hom complexes and essential surjectivity only on H⁰. -/
structure QuasiEquivalence (C D : Category.{u,v,w} k) extends C.dg.Embedding D.dg where
  dense : ∀ y, ∃ x, Nonempty (D.dg.Match (obj x) y)

/-- A chosen zigzag. Retain the alignment of objects throughout; no
claim of equality between different equivalences on Hochschild classes. -/
inductive Route : Category.{u,v,w} k → Category.{u,v,w} k → Type (max u (v+1) (w+1))
  | forward {C D} (F : QuasiEquivalence C D) : Route C D
  | symm {C D} (F : Route C D) : Route D C
  | trans {C D E} (F : Route C D) (G : Route D E) : Route C E

namespace Route
variable {C D E : Category.{u,v,w} k}

def carries : {C D : Category.{u,v,w} k} → Route C D → C.Obj → D.Obj → Prop
  | _,D,.forward F,x,y => Nonempty (D.dg.Match (F.obj x) y)
  | _,_,.symm F,x,y => carries F y x
  | _,_,.trans F G,x,y => ∃ z, carries F x z ∧ carries G z y

theorem total (r : Route C D) :
    (∀ x, ∃ y, r.carries x y) ∧ (∀ y, ∃ x, r.carries x y) := by
  induction r with
  | @forward C D F => exact ⟨fun x => ⟨F.obj x,⟨Table.Match.refl D.dg (F.obj x)⟩⟩,F.dense⟩
  | symm _ ih => exact ⟨ih.2,ih.1⟩
  | trans F G ih jh =>
    constructor
    · intro x
      obtain ⟨z,hz⟩ := ih.1 x
      obtain ⟨y,hy⟩ := jh.1 z
      exact ⟨y,z,hz,hy⟩
    · intro y
      obtain ⟨z,hz⟩ := jh.2 y
      obtain ⟨x,hx⟩ := ih.2 z
      exact ⟨x,z,hx,hz⟩

#print axioms total
end Route
end HigherReconstruction.PointRecovery.Morita
end
