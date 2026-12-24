import HigherReconstruction.KEColumn
import HigherReconstruction.KDLabel

/-! The exact degree-zero stable read of one actual free-column
Booth comparison transported along a chosen reduced dg path.
This is independent of the D5 matrix-factorization framework and
only uses the same actual free column and its coefficient action.
The read of an individual class is forced by the genuine stable
image injectivity, not a new ordinary label hypothesis. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.FreeComponent
open HHPrimitive HHPrimitive.COS Periodic FiniteQuotient FiniteQuotient.Standard
open Periodic.Cat Periodic.Cat.DG
universe u v
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {k R M V : Type u} [Field k] [CommRing R] [Algebra k R]
variable [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable [AddCommGroup V] [Module R V] [Module.Finite R V]
variable {Perf : Cat.Perfect.{u,v} k} {e : V ≃ₗ[R] (R × M)} (r : FreeComponent Perf e)

theorem actualFreeColumnReducedPathStableClass85
    (on : r.onCoefficients)
    {L : AlgebraDG k} (z : Zigzag L (r.sg.B.endDG (r.Γ M)))
    (x : H (full ((C R M).data k)) 0) (y : H L 0)
    (w : Stable R M)
    (read : r.sg.B.cohom (r.Γ M) (r.Γ M) 0 (z.equiv 0 y) = r.image.stableClass w)
    (eq : r.booth.xi.onH 0 x = (r.fromReduced z).equiv 0 y) :
    (actual k).symm (fullH0 ((C R M).data k) x) = w := by
  have h₁ := r.zero_read on x
  rw [eq,r.fromReduced_H z 0 y] at h₁
  have on' : r.image.OnRegular e r.column r.src (G₀:=r.F) := on
  have coeff := r.image.on_regular e r.column r.arrow r.src r.comparison on'
  have inj := (r.image.stable_bijective r.free r.sg.B
    e r.column r.booth coeff).injective
  exact inj (h₁.symm.trans read)

#print axioms actualFreeColumnReducedPathStableClass85
end HigherReconstruction.PeifferBar.Adjoined.FreeComponent
end
