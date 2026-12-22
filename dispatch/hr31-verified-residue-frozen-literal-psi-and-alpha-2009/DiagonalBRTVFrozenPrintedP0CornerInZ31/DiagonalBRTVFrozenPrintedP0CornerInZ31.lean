import HigherReconstruction.DiagonalBRTVFrozenPrintedP0ResiduePath31
import HigherReconstruction.DiagonalFrozenActualPrintedP0End31

/-! The actual printed corner under the previously specified original
route, and the original object in thick(K) realizing its end dg
algebra. This is the existential, shift-invariant object assertion. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries DiagonalDGA
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential} (U : Raw A e Z K)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

include U in
theorem rawFrozenPrintedActualCornerInZ31 (nz : A.potential ≠ 0) :
    ∃ X : O, L.thickOf K X ∧
      Zigzag (A.normalized.blocks.frozenP031 A.normalized.chart.ad).algebra
        (Z.world.enhancement.dg.atLabel X) := by
  obtain ⟨X,hX,_,p⟩ := rawFrozenPrintedPrimitiveZ_named31 U nz
  let E := A.normalized.blocks.frozenP0ActualEndIso31
    A.normalized.chart.hb A.normalized.chart.ad
  have a := Zigzag.right E.symm.arrow E.symm.quasi
  have b := rawFrozenPrintedPrimitiveCoker_end31 U nz
  have c := p.ends false
  exact ⟨X,hX,a.trans (b.trans c.symm)⟩

include U in
theorem rawFrozenPrintedActualPrimitiveLocalZ31 (nz : A.potential ≠ 0) :
    ∃ X : O, L.thickOf K X ∧ IsLocalRing (H0 (Z.world.enhancement.dg.atLabel X)) := by
  obtain ⟨X,hX,p⟩ := rawFrozenPrintedActualCornerInZ31 U nz
  letI : IsLocalRing (H0 (A.normalized.blocks.frozenP031 A.normalized.chart.ad).algebra) :=
    A.normalized.blocks.frozenP0_local31 A.normalized.chart.ad
      A.normalized.normal A.normalized.chart.clean.2
  obtain ⟨q⟩ := p.viaH0
  exact ⟨X,hX,PointRecovery.Corner.via_local q⟩

#print axioms rawFrozenPrintedActualCornerInZ31
#print axioms rawFrozenPrintedActualPrimitiveLocalZ31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
