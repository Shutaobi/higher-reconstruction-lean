import HigherReconstruction.DiagonalBRTVFrozenPrintedP0Coker31
import HigherReconstruction.DiagonalBRTVOriginalLiteralAlphaMatch31

/-! Transport the actual all-E₁₁ split along the same original route,
using the very PV alpha as the residue-field mark. This proves the
existential primitive's support and end comparison, not equality
between a chosen dg path's map and the independent ordinary coker map. -/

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
local notation "Pₚ" => (frozenPrintedPrimitiveMF31 A)
local notation "K₀" => point A.normalized.chart.hb
local notation "Sₚ" => rawOriginalCokerMark31 U Pₚ
local notation "Sₖ" => U.singular.residue
set_option maxHeartbeats 750000
set_option maxRecDepth 4300

theorem frozenPrintedPrimitiveMFSplit31 (A : Split k I D) :
    (free A.normalized.potential).dg.Split
      (frozenPrintedPrimitiveMF31 A) (point A.normalized.chart.hb) :=
  PointRecovery.Morita.split (algebraMap k (P k I)) (frozenPrintedPrimitiveSplit31 A)

def rawFrozenPrintedPrimitiveResiduePair31 (nz : A.potential ≠ 0) :
    ((free A.normalized.potential).dg.full (fun i : Bool => if i then K₀ else Pₚ)).Path
      (U.singular.model.dg.full (fun i : Bool => if i then Sₖ else Sₚ)) :=
  (U.comparison.through nz).restrict _ _ (by
    rintro (_ | _)
    · exact rawOriginalCokerCarries31 U nz Pₚ
    · exact rawCanonicalThroughLiteralAlpha31 U nz)

theorem rawFrozenPrintedPrimitiveResidue_split31 (nz : A.potential ≠ 0) :
    U.singular.model.dg.Split Sₚ Sₖ :=
  ((rawFrozenPrintedPrimitiveResiduePair31 U nz).split false true).mp
    (frozenPrintedPrimitiveMFSplit31 A)

theorem rawFrozenPrintedPrimitiveCoker_end31 (nz : A.potential ≠ 0) :
    Zigzag ((free A.normalized.potential).dg.atLabel Pₚ) (U.singular.model.dg.atLabel Sₚ) :=
  (rawFrozenPrintedPrimitiveResiduePair31 U nz).ends false

theorem rawFrozenPrintedPrimitiveZ_named31 (nz : A.potential ≠ 0) :
    ∃ X : O, L.thickOf K X ∧ U.original.identify.carries X Sₚ ∧
      (Z.world.enhancement.dg.full (fun i : Bool => if i then K else X)).Path
        (U.singular.model.dg.full (fun i : Bool => if i then Sₖ else Sₚ)) := by
  obtain ⟨X,hX⟩ := U.original.identify.total.2 Sₚ
  let p := U.original.identify.restrict (fun i : Bool => if i then K else X)
    (fun i : Bool => if i then Sₖ else Sₚ) (by
      rintro (_ | _)
      · exact hX
      · exact U.original.residue)
  have hS : Z.world.enhancement.dg.Split X K :=
    (p.split false true).mpr (rawFrozenPrintedPrimitiveResidue_split31 U nz)
  have hH : Z.world.enhancement.dg.Hull K X := .summand (n:=0) hS .base
  exact ⟨X,(U.cones.hull_iff K X).mp hH,hX,p⟩

#print axioms frozenPrintedPrimitiveMFSplit31
#print axioms rawFrozenPrintedPrimitiveResiduePair31
#print axioms rawFrozenPrintedPrimitiveResidue_split31
#print axioms rawFrozenPrintedPrimitiveCoker_end31
#print axioms rawFrozenPrintedPrimitiveZ_named31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
