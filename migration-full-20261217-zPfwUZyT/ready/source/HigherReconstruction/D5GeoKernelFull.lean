import HigherReconstruction.D5GeoKernelLine
import HigherReconstruction.D5GeoKernelCriterion
/-! Even without the enhanced model of supported objects, equality
of two marked lines characterizes the prescribed full algebra path.
This step no longer asks for any duality datum other than that in the
marked comparison itself. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K]

open Ordered Odd ResidueDual ResidueDual.Series
attribute [local instance] Ordered.scalars tower

open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 980000
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
variable {c d : K} {A A' L L' : AlgebraDG K}



open HHPrimitive Simples Transfer Fibre.MF

open FiniteQuotient Transfer.GeometryMap Transfer.GeometryMap.Reduction
attribute [local instance] Fibre.MF.scalars local_ring noeth
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 800000
set_option maxRecDepth 6500

variable [CharZero K]

attribute [local instance] MarkedData.addM MarkedData.baseM MarkedData.vecM MarkedData.scalars MarkedData.ambient
  MarkedData.compatible MarkedData.addA MarkedData.modA MarkedData.ring MarkedData.alg

attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg
  Exhibit.ring Exhibit.alg
set_option maxHeartbeats 1600000

set_option maxHeartbeats 2400000


open PeifferBar PeifferBar.Adjoined
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000

namespace MarkedData
attribute [local instance] complete finiteM nonzeroM no_free Adjoined.neActual
  Corner.finite Series.isLocal Series.isNoetherian
open FiniteQuotient.Standard PeifferLinear PeifferBridge TwoTerm
variable (T : MarkedData c) (S : MarkedData d) (base : Block.RootCondition K)

set_option maxHeartbeats 5200000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 420000


theorem actual_residue (c : K) :
    Function.Surjective (algebraMap K (Local.BaseRing c ⧸
      IsLocalRing.maximalIdeal (Local.BaseRing c))) := by
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Affine.residue c y,?_⟩
  change Ideal.Quotient.mk _ (algebraMap K (Local.BaseRing c) (Affine.residue c y)) =
    Ideal.Quotient.mk _ y
  rw [Ideal.Quotient.eq,←IsLocalRing.eq_maximalIdeal (Affine.germ_maximal c),
    Affine.residue_max,RingHom.mem_ker,map_sub]
  change MvPowerSeries.constantCoeff (MvPowerSeries.C (Affine.residue c y) : Formal.S K) -
    Affine.residue c y = 0
  rw [MvPowerSeries.constantCoeff_C,sub_self]

namespace Side
variable {T S base} (a : T.Side base) (b : S.Side base)
    (cos : COS.HasEnvelope a.nccr.transfer.M a.nccr.transfer.m)
    {R : Type u} [Ring R] [Algebra K R]
    (D : Pack K R) (α : T.Ordinary ≃ₐ[K] R) (δ : S.Ordinary ≃ₐ[K] R)
    (β : R ≃ₐ[K] R)

include cos in
theorem over_iff :
    First.move D β (a.line D α) = b.line D δ ↔
      fullOver T.W S.W ((α.trans β).trans δ.symm) :=
  First.kernel_marked T.W S.W (T.markedPack base) (S.markedPack base)
    (a.coefficient T.sectionChoice) (b.coefficient S.sectionChoice)
    T.sectionChoice S.sectionChoice D α δ a.nccr.inputs b.nccr.inputs
    base (actual_residue c) (actual_residue d) cos β

include cos in
theorem marked_iff :
    First.move D β (a.line D α) = b.line D δ ↔
    ∃ z : COS.Zigzag T.Q S.Q,
      ∀ v, δ (fullH0 S.W (z.equiv 0 v)) = β (α (fullH0 T.W v)) :=
  (a.over_iff b cos D α δ β).trans (First.matched T.W S.W α δ β)

include cos in
theorem unmarked_iff :
    b.line D δ ∈ First.family D (a.line D α) ↔
    ∃ φ : T.Ordinary ≃ₐ[K] S.Ordinary, fullOver T.W S.W φ :=
  First.kernel_orbit T.W S.W (T.markedPack base) (S.markedPack base)
    (a.coefficient T.sectionChoice) (b.coefficient S.sectionChoice)
    T.sectionChoice S.sectionChoice D α δ a.nccr.inputs b.nccr.inputs
    base (actual_residue c) (actual_residue d) cos

end Side
end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
