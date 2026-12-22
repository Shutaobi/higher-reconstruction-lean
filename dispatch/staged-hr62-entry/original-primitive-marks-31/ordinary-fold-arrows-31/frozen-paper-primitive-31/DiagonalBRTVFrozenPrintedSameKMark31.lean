import HigherReconstruction.DiagonalBRTVFrozenPrintedP0OriginalAlpha31
import HigherReconstruction.DiagonalEnhancementCone

/-! The final change of mark takes place entirely in the original S:
leave the printed primitive's coker fixed and replace the same K-coker
by κ using its specified PV cocycle. The actual match, not merely a
Prop-valued object-path, is kept as data. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential} (U : Raw A e Z K)

def frozenPrintedSameKLeft31 : Bool → U.singular.model.Obj
  | false => rawOriginalCokerMark31 U (frozenPrintedPrimitiveMF31 A)
  | true => rawOriginalCokerMark31 U (point A.normalized.chart.hb)

def frozenPrintedSameKRight31 : Bool → U.singular.model.Obj
  | false => rawOriginalCokerMark31 U (frozenPrintedPrimitiveMF31 A)
  | true => U.singular.residue

def frozenPrintedSameKMatch31 (nz : A.potential ≠ 0) :
    ∀ i : Bool, U.singular.model.dg.Match
      (frozenPrintedSameKLeft31 U i) (frozenPrintedSameKRight31 U i)
  | false => Table.Match.refl _ _
  | true => rawOriginalLiteralAlphaMatch31 U nz

theorem frozenPrintedSameKMatch_alpha31 (nz : A.potential ≠ 0) :
    Table.degreeZero (frozenPrintedSameKMatch31 U nz true).f = selectedPVAlphaClass31 U :=
  rawOriginalLiteralAlphaMatch31_read U nz

abbrev frozenPrintedSameKBridge31 (nz : A.potential ≠ 0) :=
  Table.Stitch.bridge (frozenPrintedSameKMatch31 U nz)

theorem frozenPrintedSameKPath31 (nz : A.potential ≠ 0) :
    (U.singular.model.dg.full (frozenPrintedSameKLeft31 U)).Path
      (U.singular.model.dg.full (frozenPrintedSameKRight31 U)) :=
  Table.Stitch.path (frozenPrintedSameKMatch31 U nz)

#print axioms frozenPrintedSameKMatch31
#print axioms frozenPrintedSameKMatch_alpha31
#print axioms frozenPrintedSameKBridge31
#print axioms frozenPrintedSameKPath31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
