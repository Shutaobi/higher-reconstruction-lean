import HigherReconstruction.D5GeoKoszulParameters

/-!
If p,q are regular on M, the same two cancellation properties hold
on Hom(P,M) for every P. A pointwise quotient is linear because
multiplication by p on M is injective.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
namespace Koszul
open FiniteQuotient.Recognition.Periodic
open Depth
universe u
variable {R M P N : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]
    {p q r : R}
set_option maxHeartbeats 300000

variable (reg : Weak M [q,p])
include reg

theorem hom_cancel {a b : P →ₗ[R] M} (e : p • a=p • b) : a=b := by
  apply LinearMap.ext
  exact fun v => cancel reg (LinearMap.congr_fun e v)

theorem hom_second (a b : P →ₗ[R] M) (e : q • a=p • b) :
    ∃ c : P →ₗ[R] M, p • c=a := by
  choose c hc using fun v => second reg (a v) (b v) (LinearMap.congr_fun e v)
  let u : P →ₗ[R] M := {
    toFun := c
    map_add' := by
      intro v w
      apply cancel reg
      change p • c (v+w) = p • (c v + c w)
      rw [smul_add,hc,hc,hc,map_add]
    map_smul' := by
      intro t v
      apply cancel reg
      change p • c (t • v)=p • t • c v
      rw [smul_comm p t, hc, hc, map_smul] }
  exact ⟨u,LinearMap.ext hc⟩

end Koszul
end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
