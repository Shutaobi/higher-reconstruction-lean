import HigherReconstruction.D5GeoKernelOddRead
import HigherReconstruction.D5GeoJetKeller
/-! A common overfield for the two parameters suffices. No choice of a
lift of any contact over that field to a map over the starting field. -/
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
  (a : T.Side base) (b : S.Side base)


namespace On
variable {a b} (x : On a M B P) (y : On b M B P)
  (cos : COS.HasEnvelope a.nccr.transfer.M a.nccr.transfer.m)
  {R : Type} [Ring R] [Algebra K R] (D : Pack K R)
  (α : T.Ordinary ≃ₐ[K] R) (δ : S.Ordinary ≃ₐ[K] R)

open ContactDescent.Small
open Characteristic.K.HExt.Polar (Through)

open ContactDescent.Small.Bridge Characteristic.K.HExt.Unary.Monomial.Graph.Angular
universe w z
include x y cos in
theorem jet_comparison {F : Type} [Field F] [CharZero F]
    (A₁ : Type w) (A₂ : Type z) [Field A₁] [Field A₂]
    (ext : Universal K F) (roots : Block.RootCondition F)
    (ex : Kadeishvili.{0,0} K) (step : Crossing.{0,0} K)
    (cmp : Uniqueness.{0,0} F)
    (ne : c ≠ d) (eq : a.orbit D α = b.orbit D δ) :
    let A := First.residual c M
    let C := First.residual d M
    ∃ L : Subfield K, Countable L ∧ ∃ (ι : L →+* F)
        (U : Packet L A.residual C.residual true (Coord A.residual true)),
      U.Valid ∧
      MvPowerSeries.map L.subtype U.left.f = A.h ∧
      ContactDescent.Small.columns L.subtype U.left.b = A.reduced ∧
      MvPowerSeries.map L.subtype U.right.f = C.h ∧
      ContactDescent.Small.columns L.subtype U.right.b = C.reduced ∧
      Reduced (MvPowerSeries.map ι U.left.f) (MvPowerSeries.map ι U.right.f) true
        (ContactDescent.Small.columns ι U.left.b) (ContactDescent.Small.columns ι U.right.b) ∧
      ¬ Through 22 (MvPowerSeries.map ι U.left.f) (MvPowerSeries.map ι U.right.f) ∧
      (∀ (X : Spec F A.residual A₁) (Y : Spec F C.residual A₂),
        X.h = MvPowerSeries.map ι U.left.f → Y.h = MvPowerSeries.map ι U.right.f →
        X.Square → Y.Square → X.Classify → Y.Classify →
        X.AtKoszul (ContactDescent.Small.columns ι U.left.b) →
        Y.AtKoszul (ContactDescent.Small.columns ι U.right.b) →
        Nonempty (X.Keller Y true)) :=
  First.jet_keller M A₁ A₂ ext roots ex step cmp
    (x.odd_obstruction y cos D α δ ne eq).1 ne

end On
end MarkedData
end Disk
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
