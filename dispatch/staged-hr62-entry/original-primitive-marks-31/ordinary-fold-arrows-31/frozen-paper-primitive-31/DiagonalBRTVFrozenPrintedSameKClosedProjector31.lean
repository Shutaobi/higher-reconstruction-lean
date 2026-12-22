import HigherReconstruction.DiagonalBRTVFrozenPrintedSameKRetraction31

/-! The exact projector of the same printed primitive is a single
closed bridge arrow, whose two actual diagonal entries are the
corresponding chosen compositions. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries DiagonalEnriched
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
open DiagonalClasses (cls cls_eq cls_pick onH onH_cls onH_bij)
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential} (U : Raw A e Z K)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000


theorem frozenPrintedSameKClosedProjector31 (nz : A.potential ≠ 0) :
    ∃ q : (frozenPrintedSameKBridge31 U nz).ZMap true true 0,
      ((Table.Stitch.left (frozenPrintedSameKMatch31 U nz)).f true true).app 0 q.val =
        (U.singular.model.dg.zcomp (zero_add (0 : ℤ))
          (frozenPrintedSameKIncLeft31 U) (frozenPrintedSameKRetLeft31 U)).val ∧
      ((Table.Stitch.right (frozenPrintedSameKMatch31 U nz)).f true true).app 0 q.val =
        (U.singular.model.dg.zcomp (zero_add (0 : ℤ))
          (frozenPrintedSameKIncRight31 U nz) (frozenPrintedSameKRetRight31 U nz)).val := by
  obtain ⟨i,p,hi,hi',hp,hp',_⟩ := frozenPrintedSameKRetractBoundary31 U nz
  let e₀ := zero_add (0 : ℤ)
  refine ⟨(frozenPrintedSameKBridge31 U nz).zcomp e₀ i p,?_,?_⟩
  · have q := (Table.Stitch.left (frozenPrintedSameKMatch31 U nz)).mul e₀ i.val p.val
    rw [hi,hp] at q
    exact q
  · have q := (Table.Stitch.right (frozenPrintedSameKMatch31 U nz)).mul e₀ i.val p.val
    rw [hi',hp'] at q
    exact q

#print axioms frozenPrintedSameKClosedProjector31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
