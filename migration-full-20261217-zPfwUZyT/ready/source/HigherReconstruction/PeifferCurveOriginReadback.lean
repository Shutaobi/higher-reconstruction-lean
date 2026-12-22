import HigherReconstruction.PeifferCurveStableReadback
import HigherReconstruction.JCShare
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff
open scoped Classical
set_option maxHeartbeats 1000000
variable {k R U M N : Type} [Field k] [CommRing R] [CommRing U]
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module U N]
  [Algebra k R] [Algebra k U] [Module k M] [Module k N]
  [IsScalarTower k R M] [IsScalarTower k U N]
  [IsLocalRing R]

variable (φ : Stable R M ≃ₐ[k] Stable U N)
    (ψ : (C R M).A k ≃ₐ[k] (C U N).A k)

/-- Read the two R138 origin branches on the actual stable End algebras.
In the nonisolated branch, retain the very same zigzag and identify its
effect on every class of an original endomorphism. -/
theorem origin_readback (h : Origin φ ψ) :
    (Isolated R → stableMark ψ = φ) ∧
    (¬ Isolated R → ∃ z : DG.Zigzag (Source.dg ((C R M).data k)) (Source.dg ((C U N).data k)),
      induced ((C R M).data k) ((C U N).data k) z = ψ ∧
      stableInduced z = stableMark ψ ∧
      ∀ f : Module.End R M, actual k (stableMark ψ (Ideal.Quotient.mk (freeIdeal R M) f)) =
        induced ((C R M).data k) ((C U N).data k) z ((C R M).read k (push f))) := by
  refine ⟨fun hi => ?_,fun hn => ?_⟩
  · rw [h.1 hi, stableMark_stated]
  · obtain ⟨z,hz⟩ := h.2 hn
    have e : stableInduced z = stableMark ψ := congrArg stableMark hz
    exact ⟨z,hz,e,fun f => e ▸ stableInduced_mk z f⟩

#print axioms origin_readback
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve

