import HigherReconstruction.DiagonalPointHZeroMap
import HigherReconstruction.HHBarCharUpperSpan
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

/-- The manuscript's quasi-isomorphism relation: finite zigzags, strict
unital arrows over k, every arrow a quasi-isomorphism, no chosen period. -/
inductive Zigzag : DiagonalDGA.Algebra.{u,v} k → DiagonalDGA.Algebra.{u,v} k → Prop
  | right {B C} (f : Morphism (RingHom.id k) B C) (h : Quasi f.f) : Zigzag B C
  | symm {B C} (h : Zigzag B C) : Zigzag C B
  | trans {B C D} (h : Zigzag B C) (h' : Zigzag C D) : Zigzag B D

namespace Zigzag

variable {B C : DiagonalDGA.Algebra.{u,v} k}

theorem refl (B : DiagonalDGA.Algebra.{u,v} k) : Zigzag B B := by
  let f : Morphism (RingHom.id k) B B := ⟨Chain.id _,rfl,fun _ _ _ => rfl⟩
  exact right f ⟨fun _ y h => ⟨y,h,0,by rw [map_zero,add_zero];rfl⟩,fun _ _ _ h => h⟩

theorem viaComparison (s : Span B C) : Zigzag B C :=
  (right s.l s.lq.quasi).symm.trans (right s.r s.rq.quasi)

theorem viaH0 (h : Zigzag B C) : Nonempty (H0 B ≃+* H0 C) := by
  induction h with
  | right f hf => exact ⟨H0.via f hf⟩
  | symm _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨e.symm⟩
  | trans _ _ ih jh =>
    obtain ⟨e⟩ := ih
    obtain ⟨f⟩ := jh
    exact ⟨e.trans f⟩

#print axioms refl
#print axioms viaComparison
#print axioms viaH0
end Zigzag
end HigherReconstruction.PointRecovery.Morita
end
