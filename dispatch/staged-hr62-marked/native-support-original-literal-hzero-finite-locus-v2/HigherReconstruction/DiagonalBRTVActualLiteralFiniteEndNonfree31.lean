import HigherReconstruction.DiagonalBRTVLiteralEntryCokerStableEndLinear31
import HigherReconstruction.DiagonalBRTVLiteralEntryCokerRep31
import HigherReconstruction.HHPeriodClosed

/-! Finite-dimensional H⁰ of an actual original literal factorization
is detected by the nonfree locus of its own Coker module, via its own
verified finite free cover and explicitly checked k-linear comparison.
No triangulated order relation is assumed or inferred here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 5250
set_option synthInstance.maxHeartbeats 165000

private abbrev finiteEndCoverLiteral31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => finiteEndCoverLiteral31 k F

theorem actualLiteralCoker_finiteHZeroEnd_iff_nonfreeClosed31 (Q : Z2.Label F) (a : Affine F)
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)] :
    FiniteDimensional k ((ℒ).Hom Q Q 0) ↔
      (s.actualLiteralEntryCokerRep31).nf Q ⊆ {IsLocalRing.maximalIdeal R} := by
  let c := s.actualLiteralEntryCokEvenCover31 Q.down
  letI : Module k (s.entryCok Q.down).M :=
    Module.compHom (s.entryCok Q.down).M (algebraMap k R)
  letI : IsScalarTower k R (s.entryCok Q.down).M := (s.actualLiteralEntryCokerRep31).tower Q
  letI : Module k c.stable := Module.compHom c.stable (algebraMap k R)
  let e : (ℒ).Hom Q Q 0 ≃ₗ[k] c.stable := s.actualLiteralCokerEndCoverLinearEquiv31 (Q:=Q) a.nonzerodivisor
  have h : FiniteDimensional k ((ℒ).Hom Q Q 0) ↔ FiniteDimensional k c.stable := by
    constructor
    · intro u
      letI := u
      exact FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
    · intro u
      letI := u
      exact FiniteDimensional.of_injective e.toLinearMap e.injective
  exact h.trans (c.finite_iff_nonfree k)

#print axioms actualLiteralCoker_finiteHZeroEnd_iff_nonfreeClosed31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
