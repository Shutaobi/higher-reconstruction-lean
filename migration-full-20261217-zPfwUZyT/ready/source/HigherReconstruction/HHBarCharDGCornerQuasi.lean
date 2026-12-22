import HigherReconstruction.HHBarCharDGCornerMap

noncomputable section
namespace HigherReconstruction.Characteristic.Corner
open DiagonalTower DiagonalDGA DiagonalWeights DiagonalTensor DiagonalEnriched
universe u v
variable {k : Type u} [Field k] {B C : DiagonalDGA.Algebra.{u,v} k}
  {i j n r s : ℤ}
set_option maxHeartbeats 500000

namespace Idem
variable (P : Idem B)

variable (f : Morphism (RingHom.id k) B C)

/-- A strict dg algebra map carries the two idempotent projections
to one another, hence recovers its original lift/detection witnesses
by taking the indicated corners. No projectivity is required. -/
theorem quasi (q : Quasi f.f) : Quasi (P.induced f).f where
  lift n y hy := by
    have dy : (P.image f).c.d (n+1) y = 0 := hy
    have d : C.c.d (n+1) ((P.image f).embed.app _ y) = 0 := by
      rw [(P.image f).embed.comm,dy,map_zero]
    obtain ⟨x,hx,w,hw⟩ := q.lift n ((P.image f).embed.app _ y) d
    refine ⟨P.project.app _ x,?_, (P.image f).project.app n w,?_⟩
    · change P.c.d _ (P.project.app _ x) = 0
      rw [P.project.comm,hx,map_zero]
    · have e : f.f.app (n+1) x + (forget (RingHom.id k) C.c).d n w =
          (P.image f).embed.app _ y := hw
      have z := congrArg ((P.image f).project.app (n+1)) e
      change (P.image f).project.app (n+1) (_ + C.c.d n w) = _ at z
      rw [map_add,← P.natural,← (P.image f).project.comm,(P.image f).retract] at z
      exact z
  detect n x hx h := by
    obtain ⟨w,hw⟩ := h
    have dx : P.c.d (n+1) x = 0 := hx
    have d : B.c.d (n+1) (P.embed.app _ x) = 0 := by rw [P.embed.comm,dx,map_zero]
    have e : (P.image f).c.d n w = (P.induced f).f.app _ x := hw
    obtain ⟨z,hz⟩ := q.detect n (P.embed.app _ x) d ⟨(P.image f).embed.app n w,by
      change C.c.d n ((P.image f).embed.app n w) = _
      rw [(P.image f).embed.comm,e];rfl⟩
    refine ⟨P.project.app n z,?_⟩
    change P.c.d n (P.project.app n z) = _
    rw [P.project.comm,hz,P.retract]

#print axioms quasi
end Idem


end HigherReconstruction.Characteristic.Corner
