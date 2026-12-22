import HigherReconstruction.DiagonalBRTVOriginalPrimitiveCokerMarks31
import HigherReconstruction.DiagonalBRTVOriginalPVMarkedCone31

/-! Choose the actual original PV arrow's closed representative as
the forward leg of the original residue mark. Neither the inverse
witness nor the path is assumed to compare arbitrary other morphisms. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
open DiagonalClasses (cls pick cls_pick)
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K)
local notation "K₀" => point A.normalized.chart.hb
local notation "S₀" => rawOriginalCokerMark31 U K₀
local notation "Sₖ" => U.singular.residue

def rawOriginalLiteralAlphaMatch31 (nz : A.potential ≠ 0) :
    U.singular.model.dg.Match S₀ Sₖ := by
  let T := U.singular.model.dg
  have hpv : T.Invertible (selectedPVAlphaClass31 U) :=
    U.pv (parameters k I) (A.preserves_nonzero nz) A.normalized.chart.h _ A.normalized.chart.hb
  let q := Classical.choose hpv
  let hq := Classical.choose_spec hpv
  refine ⟨selectedPVAlphaLift31 U,pick (T.hom Sₖ S₀) 0 q,?_,?_⟩
  · change T.comp (zero_add (0:ℤ)) (cls (T.hom Sₖ S₀) 0 (pick (T.hom Sₖ S₀) 0 q))
      (Table.degreeZero (selectedPVAlphaLift31 U)) = T.ident S₀
    rw [cls_pick,selectedPVAlphaLift_cls31 U]
    exact hq.1
  · change T.comp (zero_add (0:ℤ)) (Table.degreeZero (selectedPVAlphaLift31 U))
      (cls (T.hom Sₖ S₀) 0 (pick (T.hom Sₖ S₀) 0 q)) = T.ident Sₖ
    rw [selectedPVAlphaLift_cls31 U,cls_pick]
    exact hq.2

theorem rawOriginalLiteralAlphaMatch31_read (nz : A.potential ≠ 0) :
    Table.degreeZero (rawOriginalLiteralAlphaMatch31 U nz).f = selectedPVAlphaClass31 U :=
  selectedPVAlphaLift_cls31 U

theorem rawCanonicalThroughLiteralAlpha31 (nz : A.potential ≠ 0) :
    (U.comparison.through nz).carries K₀ Sₖ := by
  exact ⟨_, (ordinary A.normalized.potential).raw_at (Source.splitClosed A) K₀,
    _, U.orlov.by_entry U.coker (Source.regular_fibre A nz) K₀,
    ⟨rawOriginalLiteralAlphaMatch31 U nz⟩⟩

#print axioms rawOriginalLiteralAlphaMatch31
#print axioms rawOriginalLiteralAlphaMatch31_read
#print axioms rawCanonicalThroughLiteralAlpha31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
