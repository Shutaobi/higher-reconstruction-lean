import HigherReconstruction.NBVdB
import HigherReconstruction.NBRoot

/-!
# The Brown–Wemyss branch returns the map actually induced by a Ginzburg zigzag
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition IsLocalRing
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)

set_option maxHeartbeats 2900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000

variable {k : Type} [Field k] {R U M N : Type} [CommRing R] [CommRing U]
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module U N]
  [Algebra k R] [Algebra k U] [Module k M] [Module k N]
  [IsScalarTower k R M] [IsScalarTower k U N]
  (φ : Stable R M ≃ₐ[k] Stable U N)

def stated : (C R M).A k ≃ₐ[k] (C U N).A k :=
  ((actual (T:=R) (M:=M) k).symm.trans φ).trans (actual (T:=U) (M:=N) k)

theorem track (f : Module.End R M) :
    stated φ ((C R M).read k (push f)) =
      actual k (φ (Ideal.Quotient.mk (freeIdeal R M) f)) := by
  rw [←actual_mk,stated,AlgEquiv.trans_apply,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]

variable [IsNoetherianRing R] [IsNoetherianRing U] [IsLocalRing R] [IsLocalRing U]
  [Module.Finite R M] [Module.Finite U N] [IsAdicComplete (maximalIdeal R) R]
  [IsAdicComplete (maximalIdeal U) U] [CharZero k]

include φ in
theorem nonisolated (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (r : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
    (u : Function.Surjective (algebraMap k (U ⧸ maximalIdeal U)))
    (listed : Single.Listed k (Stable R M)) (f : FullPresentation M r) (g : FullPresentation N u) :
    ∃ z : PCDual.Ordinary.DG.Zigzag (Source.dg ((C R M).data k)) (Source.dg ((C U N).data k)),
      fullOver ((C R M).data k) ((C U N).data k) (induced ((C R M).data k) ((C U N).data k) z) := by
  have h := listed_change (actual (T:=R) (M:=M) k) listed
  have l := listed_change (stated φ) h
  exact listed_over ((C R M).data k) ((C U N).data k) ch nul h
    (model_from_full ch nul r f h) (model_from_full ch nul u g l) (stated φ)

#print axioms stated
#print axioms track
#print axioms nonisolated
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
