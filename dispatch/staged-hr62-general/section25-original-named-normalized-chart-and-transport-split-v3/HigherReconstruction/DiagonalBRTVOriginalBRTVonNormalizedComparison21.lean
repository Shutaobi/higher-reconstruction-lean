import HigherReconstruction.DiagonalSelectedTwMixed

/-! The first, normalized comparison projection of the original both-chart
application. The unneeded raw-presentation conjunct is not elaborated by
consumers of this actual fibre. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian Axis.MatrixBar.FirstJet
variable {k I D R : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]

theorem originalBRTVon_normalizedComparison21
    {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential} {Z : Singularity k R}
    (src : Split.BRTVon Z) (nz : A.potential ≠ 0) :
    Nonempty (Singularity.Comparison A e Z) := by
  have h : Nonempty (Singularity.FullSource (Source.presentation A e) Z) :=
    src _ (A.preserves_nonzero nz) A.normalized.chart.h (Source.adjusted A e)
  obtain ⟨w⟩ := h
  exact ⟨⟨w.orlov,w.coker,w.pv⟩⟩

#print axioms originalBRTVon_normalizedComparison21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
