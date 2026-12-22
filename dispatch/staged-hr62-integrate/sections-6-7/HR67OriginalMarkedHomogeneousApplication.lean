import HigherReconstruction.HR67ActualEquationOriginalMarkedBoundary
import HigherReconstruction.NWPath

/-! # The arbitrary homogeneous §7.5 input on the two chosen original ends

Use the very same marked H-zero inputs as the listed application, but replace
membership in the Brown list by a common honest homogeneous minimal
presentation. The dg and first-window paths precede the residue-duality
comparison and do not determine a prescribed stable-algebra isomorphism. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open HHPrimitive PeifferBar PeifferBar.Adjoined HHBarMap.DGSide
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open scoped Classical

variable {k R M U N : Type} [Field k] [CharZero k]
    [CommRing R] [Algebra k R] [AddCommGroup M] [Module R M] [Module k M]
    [IsScalarTower k R M] [Module.Finite R M] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R]
    [CommRing U] [Algebra k U] [AddCommGroup N] [Module U N] [Module k N]
    [IsScalarTower k U N] [Module.Finite U N] [IsLocalRing U] [IsNoetherianRing U]
    [IsAdicComplete (maximalIdeal U) U]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
    (a' : N ≃ₗ[U] ∀ _ : Unit, N)
    (res' : Function.Surjective (algebraMap k (U ⧸ maximalIdeal U)))

/-- The ordinary half of §7.5 on the original two chosen augmentations.
The map in all three comparisons is the same induced conjugated label. -/
theorem originalMarkedHomogeneousDataFromActualHZero
    {D : EndAugmented (k:=k) a} {D' : EndAugmented (k:=k) a'}
    (P : OriginalSingleCurveHZeroInput a res D)
    (Q : OriginalSingleCurveHZeroInput a' res' D')
    {A L : Type} [Ring A] [Algebra k A] [Fintype L]
    (α : (C R M).A k ≃ₐ[k] A) (β : (C U N).A k ≃ₐ[k] A)
    (ρ : MinPres k L A) {w : L → ℕ} (positive : ∀ i, 0 < w i)
    (homogeneous : Weights.Homogeneous w (Chain.kernel ρ))
    (chevalley : ChevalleyOpen k) (nullstellensatz : AffineNullstellensatz k) :
    ∃ (z : DG.Zigzag (Source.dg ((C R M).data k)) (Source.dg ((C U N).data k))) (σ : A ≃ₐ[k] A),
      induced ((C R M).data k) ((C U N).data k) z = (α.trans σ).trans β.symm ∧
      fullOver ((C R M).data k) ((C U N).data k) ((α.trans σ).trans β.symm) ∧
      windowOver ((C R M).data k) ((C U N).data k) ((α.trans σ).trans β.symm) := by
  have p := OriginalSingleCurveHZeroInput.hasMarkedModel a res P
  have q := OriginalSingleCurveHZeroInput.hasMarkedModel a' res' Q
  have m := model_from_literal_min ρ res (p.literal a res) α
  have n := model_from_literal_min ρ res' (q.literal a' res') β
  exact homogeneous_data ((C R M).data k) ((C U N).data k)
    α β ρ positive homogeneous chevalley nullstellensatz m n

#print axioms originalMarkedHomogeneousDataFromActualHZero
end HigherReconstruction.FiniteQuotient.Recognition
end
