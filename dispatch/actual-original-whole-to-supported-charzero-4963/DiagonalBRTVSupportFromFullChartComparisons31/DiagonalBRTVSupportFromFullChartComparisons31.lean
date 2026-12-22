import HigherReconstruction.DiagonalSelectedTwCycle

/-! Restrict the original whole-model OnPerfect to the true
residue-generated hulls. The two source chart comparisons suffice
for the triangulated/Karoubi gates. The actual finite-End test uses
the unchanged same-model SupportModels, not a mask or guessed mark. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open FormalSeriesPartial PointRecovery.Morita HHPrimitive
open BRTV BRTV.Hyperbolic
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 180000

variable {k I I' J J' : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype I'] [DecidableEq I'] [Fintype J']
    (D : Split k I J) (E : Split k I' J')
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
    [IsLocalRing R] [IsLocalRing R'] {Z : Singularity k R} {Z' : Singularity k R'}

theorem support_from_full_from_comparisons31
    {e : R ≃ₐ[k] Hyp D.potential} {e' : R' ≃ₐ[k] Hyp E.potential}
    (X : Singularity.Comparison D e Z) (Y : Singularity.Comparison E e' Z')
    (nz : D.potential ≠ 0) (nz' : E.potential ≠ 0)
    (s : SupportModel Z) (t : SupportModel Z')
    (p : OnPerfect Z'.model Z.model) :
    Nonempty (OnPerfect Z'.supported Z.supported) := by
  let r := p.descend
    (singular_ready (E.preserves_nonzero nz') E.normalized.chart.h Y.orlov)
    (singular_ready (D.preserves_nonzero nz) D.normalized.chart.h X.orlov)
  obtain ⟨q⟩ := on_hulls (E.on_point e' t) (D.on_point e s) r
  exact ⟨intrinsicPerf _ (Y.eligible nz'), intrinsicPerf _ (X.eligible nz), q⟩

#print axioms support_from_full_from_comparisons31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
