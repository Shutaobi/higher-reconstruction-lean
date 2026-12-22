import HigherReconstruction.DiagonalBRTVZeroEndpointConeTest31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetZeroStalk31
import HigherReconstruction.DiagonalBRTVOriginalResidueIdentNonzero31
import HigherReconstruction.DiagonalBRTVOriginalProjectionCycleSection31

/-!
On the identical original S, the literal projected zero coherent
stalk represents a cone of the selected original PV arrow with its
zero cone rows. This actual witness is not the strict image of the
native split matrices, because the original residue identity is
nonzero in H⁰. The assertion concerns this one representative;
it does not rule out all other choices of represented cone.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open MvPowerSeries FormalDiagonalHessian DiagonalMixed
open PointRecovery PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
universe u w
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type w} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential} (U : Raw A e Z K)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem originalSelectedZeroConeTest_not_matrix31 (nz : A.potential ≠ 0) :
    let s := presentation A e
    let M := s.cokernel (point A.normalized.chart.hb)
    let N := Coh.residue R
    let f := originalProjectionCycle31 U.singular (M:=M) (N:=N)
      (s.comparison A.normalized.chart.h A.normalized.chart.hb)
    let W := U.singular.coh.atModule (Projection.zeroCoherent31 R)
    let c := Table.zeroEndpointConeTest31 f W
    c.represents ∧ ¬ Nonempty (Table.SplitConeMatrix31 c) := by
  dsimp only
  let s := presentation A e
  let M := s.cokernel (point A.normalized.chart.hb)
  let N := Coh.residue R
  let f := originalProjectionCycle31 U.singular (M:=M) (N:=N)
    (s.comparison A.normalized.chart.h A.normalized.chart.hb)
  have hf : U.singular.model.dg.Invertible (Table.degreeZero f) := by
    have hclass := originalProjectionCycle_cls31 U.singular (M:=M) (N:=N)
      (s.comparison A.normalized.chart.h A.normalized.chart.hb)
    change Table.degreeZero f = _ at hclass
    rw [hclass]
    exact U.pv (parameters k I) (A.preserves_nonzero nz)
      A.normalized.chart.h _ A.normalized.chart.hb
  let W := U.singular.coh.atModule (Projection.zeroCoherent31 R)
  obtain ⟨ε,hε⟩ := Projection.zeroStalk_target_primitive_exists31 U.singular.coh
  exact ⟨Table.zeroEndpointConeTest_represents31 f W hf ε hε,
    Table.zeroEndpointConeTest_noSplit31 f W (U.originalResidue_ident_ne_zero31 nz)⟩

#print axioms originalSelectedZeroConeTest_not_matrix31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
