import HigherReconstruction.DiagonalBRTVPresentation
import HigherReconstruction.DiagonalMoritaPrimitive
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! The original primitive's object label is the odd cokernel of the
literal normalized p₀-retract, viewed in the *same* canonical original
singularity table. The coker marks used here come from the actual
Orlov entry of the given Raw model. No native Word table, original
comparison J, or original PV inversion is used in that coker mark. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}

abbrev normalizedPrimitiveMF31 (A : Split k I D) : (free A.normalized.potential).Obj :=
  A.normalized.blocks.primitive A.normalized.chart.hb

theorem normalizedPrimitiveActualProj31 (A : Split k I D) :
    (A.normalized.blocks.ordinarySplit A.normalized.chart.hb).proj.val =
      A.normalized.blocks.project (fun _ => true) :=
  A.normalized.blocks.ordinary_proj A.normalized.chart.hb

theorem normalizedPrimitiveMFSplit31 (A : Split k I D) :
    (free A.normalized.potential).dg.Split
      (normalizedPrimitiveMF31 A) (point A.normalized.chart.hb) :=
  PointRecovery.Morita.split (algebraMap k (P k I))
    (A.normalized.blocks.ordinarySplit A.normalized.chart.hb)

variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K)
local notation "P₀" => normalizedPrimitiveMF31 A
local notation "K₀" => point A.normalized.chart.hb

abbrev rawOriginalCokerMark31 (V : (free A.normalized.potential).Obj) : U.singular.model.Obj :=
  U.singular.coh.atModule ((Source.presentation A e).cokernel V)

abbrev rawOriginalPrimitiveHZeroObj31 : Table.OriginalHZeroObj31 (U.singular.model.dg) :=
  ⟨rawOriginalCokerMark31 U P₀⟩

theorem rawOriginalCokerCarries31 (nz : A.potential ≠ 0) (V : (free A.normalized.potential).Obj) :
    (U.comparison.through nz).carries V (rawOriginalCokerMark31 U V) := by
  exact ⟨_, (ordinary A.normalized.potential).raw_at (Source.splitClosed A) V,
    _, U.orlov.by_entry U.coker (Source.regular_fibre A nz) V,
    ⟨Table.Match.refl _ _⟩⟩

/-- This exact pair compares the projector's source and ambient probe
with the two actual coker marks, not just unnamed equivalent objects. -/
def rawOriginalPrimitiveCokerPair31 (nz : A.potential ≠ 0) :
    ((free A.normalized.potential).dg.full (fun i : Bool => if i then K₀ else P₀)).Path
      (U.singular.model.dg.full (fun i : Bool =>
        if i then rawOriginalCokerMark31 U K₀ else rawOriginalCokerMark31 U P₀)) :=
  (U.comparison.through nz).restrict _ _ (by
    rintro (_ | _)
    · exact rawOriginalCokerCarries31 U nz P₀
    · exact rawOriginalCokerCarries31 U nz K₀)

theorem rawOriginalPrimitiveCoker_split31 (nz : A.potential ≠ 0) :
    U.singular.model.dg.Split (rawOriginalCokerMark31 U P₀) (rawOriginalCokerMark31 U K₀) :=
  ((rawOriginalPrimitiveCokerPair31 U nz).split false true).mp (normalizedPrimitiveMFSplit31 A)

theorem rawOriginalPrimitiveCoker_end31 (nz : A.potential ≠ 0) :
    PointRecovery.Morita.Zigzag ((free A.normalized.potential).dg.atLabel P₀)
      (U.singular.model.dg.atLabel (rawOriginalCokerMark31 U P₀)) :=
  (rawOriginalPrimitiveCokerPair31 U nz).ends false

#print axioms normalizedPrimitiveActualProj31
#print axioms normalizedPrimitiveMFSplit31
#print axioms rawOriginalCokerCarries31
#print axioms rawOriginalPrimitiveCokerPair31
#print axioms rawOriginalPrimitiveCoker_split31
#print axioms rawOriginalPrimitiveCoker_end31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
