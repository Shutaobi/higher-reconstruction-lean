import HigherReconstruction.D5GeoKernelRead
/-! The indexing statement over the entire field, with independent
markings on each member. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type} [Field K]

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

open First ResidueDual.Node.Chart
attribute [local instance] First.four
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 430000

attribute [local instance] isDomain
variable {T S base} {M : Morse K} {B : Cat.Perfect.{0,1} K}
  {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} K}


variable (T' : ∀ t : K, MarkedData t) (a : ∀ t, (T' t).Side base)
    (x : ∀ t, On (a t) M B P)
    (env : ∀ t, COS.HasEnvelope (a t).nccr.transfer.M (a t).nccr.transfer.m)
    (bridge : ∀ t u : K, (First.germ t).ReadPoint (First.germ u) M →
        (First.germ t).ResidualContact (First.germ u) M)
    {R : Type} [Ring R] [Algebra K R] (D : Pack K R)
    (α : ∀ t, (T' t).Ordinary ≃ₐ[K] R)

include x env bridge in
theorem orbit_injective :
    Function.Injective (fun t => (a t).orbit D (α t)) :=
  fun {t u} h => (x t).orbit_separates (x u) (env t) D (α t) (α u) (bridge t u) h

include x env bridge in
theorem orbit_disjoint :
    Pairwise (fun t u => Disjoint ((a t).orbit D (α t)) ((a u).orbit D (α u))) :=
  fun {t u} h => (x t).disjoint (x u) (env t) D (α t) (α u) (bridge t u) h

theorem orbit_independent (γ : ∀ t, (T' t).Ordinary ≃ₐ[K] R) :
    (fun t => (a t).orbit D (α t)) = (fun t => (a t).orbit D (γ t)) :=
  funext fun t => (a t).orbit_eq D (α t) (γ t)

end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
