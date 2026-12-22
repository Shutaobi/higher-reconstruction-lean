import HigherReconstruction.DiagonalBRTVRepresentedInvertibleCone31
import HigherReconstruction.DiagonalBRTVOriginalProjectionCycleSection31
import HigherReconstruction.DiagonalBRTVPresentation

/-!
For the original PV augmentation of the literal point, the actual
closed target representative has a represented cone in the original
marked S. That represented object has a degree -1 contraction.
This does not identify a cone functor on bounded source objects or
on every perfect diagnostic model.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open MvPowerSeries FormalDiagonalHessian DiagonalMixed DiagonalClasses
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

theorem originalSelectedCone_has_epsilon31 (nz : A.potential ≠ 0) :
    let s := presentation A e
    let M := s.cokernel (point A.normalized.chart.hb)
    let N := Coh.residue R
    let f := originalProjectionCycle31 U.singular (M:=M) (N:=N)
      (s.comparison A.normalized.chart.h A.normalized.chart.hb)
    ∃ (W : U.singular.model.Obj)
      (c : U.singular.model.dg.Test (U.singular.coh.atModule M) (U.singular.coh.atModule N) W),
      c.f = f ∧ c.represents ∧
        ∃ ε : (U.singular.model.dg.hom W W).X (-1),
          (U.singular.model.dg.hom W W).d (-1) ε = U.singular.model.dg.id W := by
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
  obtain ⟨W,c,hc,hrep⟩ := (U.comparison.all_pre nz).2 _ _ f
  have hcInv : U.singular.model.dg.Invertible (Table.degreeZero c.f) := by
    rw [hc]
    exact hf
  exact ⟨W,c,hc,hrep,c.coneEpsilonOfInvertible31 hrep hcInv⟩

#print axioms originalSelectedCone_has_epsilon31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
