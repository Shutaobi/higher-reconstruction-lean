import HigherReconstruction.DiagonalBRTVExactNormalizedStabilization31
import HigherReconstruction.DiagonalSelectedTwCycle

/-! Keep the original stable isomorphism, transport its rings by the
actual normalized stabilized contact, and apply the original common
middle chart and Knörrer legs. Only the exact fixed Orlov comparisons
at the endpoints are required, not a uniform BRTVon on either.
No compatibility with a designated residue is asserted on this leg. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open FormalSeriesPartial PointRecovery.Morita HHPrimitive
open BRTV BRTV.Hyperbolic
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 180000
variable {k I I' J J' : Type} [Field k] [CharZero k]
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype I'] [DecidableEq I'] [Fintype J']
    (D : Split k I J) (E : Split k I' J')
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
    [IsLocalRing R] [IsLocalRing R'] {Z : Singularity k R} {Z' : Singularity k R'}

theorem full_on_from_normalized_comparisons31
    {e : R ≃ₐ[k] Hyp D.potential} {e' : R' ≃ₐ[k] Hyp E.potential}
    (X : Singularity.Comparison D e Z) (Y : Singularity.Comparison E e' Z')
    (nz : D.potential ≠ 0) (nz' : E.potential ≠ 0)
    (roots : Block.RootCondition k) (charts : GeometricAt k) (kn : Periodicity k)
    {m n : ℕ} (w : rings D.potential m ≃ₐ[k] rings E.potential n) :
    Nonempty (OnPerfect Z'.model Z.model) := by
  obtain ⟨x⟩ := D.normalized_iterate_ring31 roots m
  obtain ⟨y⟩ := E.normalized_iterate_ring31 roots n
  let wN := (x.symm.trans w).trans y
  have dz := D.preserves_nonzero nz
  have ez := E.preserves_nonzero nz'
  have zm := iterate_nz dz m
  have zn := iterate_nz ez n
  have dm := iterate_sq D.normalized.chart.h m
  have dn := iterate_sq E.normalized.chart.h n
  letI : IsLocalRing (rings D.normalized.potential m) := quotient_local _ dm
  obtain ⟨S,bs⟩ := charts _ zm dm
  have middle : Hyperbolic.Common wN :=
    ⟨S, (bs _ zm dm AlgEquiv.refl).some.orlov, (bs _ zn dn wN).some.orlov⟩
  let r := compare_full kn dz ez D.normalized.chart.h E.normalized.chart.h middle X.orlov Y.orlov
  let P₀ := intrinsicPerf Z.model (singular_ready dz D.normalized.chart.h X.orlov)
  let P₁ := intrinsicPerf Z'.model (singular_ready ez E.normalized.chart.h Y.orlov)
  exact ⟨P₁,P₀,r.symm⟩

#print axioms full_on_from_normalized_comparisons31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
