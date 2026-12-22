import HigherReconstruction.D5GeoPointThird
import HigherReconstruction.IHData

/-! The injective hull and the degree-three comparison on the same
actual order; neither its syzygy bound nor the marked period are chosen. -/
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


/-- Resolve the presentation on an arbitrary h-adjoined algebra
before specialising to End(R ⊕ M). No restriction comparison is
derived or strengthened here. -/
abbrev bclInput {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0] :=
  NCCR.Restriction (presentation W) W.words.fragment.q

structure Categorical where
  transfer : NCCR.Transfer (presentation T.W)
  bcl : bclInput T.W
  L : AlgebraDG K
  booth : Booth T.Q L
  path : T.Path base L
  over : (T.showModel base path).Over booth (T.canon base)
  ar : T.AR base
  ld : T.LD base

namespace Categorical
variable {T S base} (z : T.Categorical base)
variable (serre : Height.Serre (Formal.S K)) (iw : NCCR.IW.Criterion K)

def cited : T.External base where
  i := {
    transfer := z.transfer
    bcl := z.bcl
    E := (hull c).E
    hull := (hull c).seed
    iw := T.actual_iw serre iw
    L := z.L
    booth := z.booth
  }
  path := z.path
  over := z.over
  ar := z.ar
  ld := z.ld

def side : T.Side base := (z.cited serre iw).realize

theorem track :
    (z.side serre iw).nccr.booth = z.booth ∧
    (z.side serre iw).nccr.period.x = (T.showModel base z.path).period.y ∧
    (z.side serre iw).nccr.period.y = (T.showModel base z.path).period.x ∧
    (∀ i, T.α base (Standard.actual K (T.s.vertex i)) =
      Disk.vertex (Weyl.diskArc (0:K)) i) :=
  (z.cited serre iw).exact_identity

include z serre iw in
theorem bound :
    ThreeBound (Local.BaseRing c) (Module.End (Local.BaseRing c)
      (Local.BaseRing c × T.M))ᵐᵒᵖ :=
  T.resolution (z.side serre iw).nccr

end Categorical
end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
