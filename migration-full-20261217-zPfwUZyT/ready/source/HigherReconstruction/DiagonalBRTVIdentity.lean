import HigherReconstruction.DiagonalBRTVKaroubi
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


namespace Table

/-- The precise conclusion of singularity-category invertibility, on
a given H⁰ morphism. -/
def Invertible (L : Table.{u,v,w} k S) {x y : S} (f : L.Hom x y 0) : Prop :=
  ∃ g : L.Hom y x 0, L.comp (zero_add 0) g f = L.ident x ∧
    L.comp (zero_add 0) f g = L.ident y

theorem Invertible.matching {L : Table.{u,v,w} k S} {x y : S} {f : L.Hom x y 0}
    (h : L.Invertible f) : Nonempty (L.Match x y) := by
  obtain ⟨g,a,b⟩ := h
  exact ⟨⟨pick _ _ f,pick _ _ g,by rw [degreeZero,degreeZero,cls_pick,cls_pick,a],
    by rw [degreeZero,degreeZero,cls_pick,cls_pick,b]⟩⟩
end Table

def Route.identityLeg (C : Category.{u,v,w} k) : Route C C :=
  .forward ⟨⟨id,Table.identity C.dg⟩,fun y => ⟨y,⟨Table.Match.refl _ _⟩⟩⟩

theorem Route.identifies {C : Category.{u,v,w} k} {x y : C.Obj}
    {f : C.dg.Hom x y 0} (h : C.dg.Invertible f) :
    (Route.identityLeg C).carries x y := h.matching

#print axioms Table.Invertible.matching
#print axioms Route.identifies
end HigherReconstruction.PointRecovery.Morita
end
