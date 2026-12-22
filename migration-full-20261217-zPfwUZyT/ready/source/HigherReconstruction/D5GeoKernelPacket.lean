import HigherReconstruction.D5GeoKernelRead
import HigherReconstruction.D5GeoDescendedPacket
/-! A collision gives the literal pair of descended residual series,
as well as the two columns and the parity in the same packet. -/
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


open ContactDescent.Small Moser.AffineZariski
universe v
include x y cos in
theorem packet_obstruction {F : Type v} [Field F]
    (ext : Universal K F) (ch : ChevalleyOpen K)
    (nul : Moser.InverseLimit.AffineNullstellensatz K)
    (ex : Existence K ((First.germ c).split M).normalized.residual)
    (along : Along K ((First.germ c).split M).normalized.residual
      ((First.germ d).split M).normalized.residual)
    (ne : c ≠ d) (eq : a.orbit D α = b.orbit D δ) :
    let A := ((First.germ c).split M).normalized
    let C := ((First.germ d).split M).normalized
    A.o.isSome = C.o.isSome ∧
    ∃ L : Subfield K, Countable L ∧ ∃ (ι : L →+* F)
        (U : Packet L A.residual C.residual A.o.isSome (Coord A.residual A.o.isSome)),
      U.Valid ∧
      MvPowerSeries.map L.subtype U.left.f = A.h ∧ columns L.subtype U.left.b = A.reduced ∧
      MvPowerSeries.map L.subtype U.right.f = C.h ∧ columns L.subtype U.right.b = C.reduced ∧
      Reduced (MvPowerSeries.map ι U.left.f) (MvPowerSeries.map ι U.right.f) A.o.isSome
        (columns ι U.left.b) (columns ι U.right.b) ∧
      ¬ Characteristic.K.HExt.Polar.Contact
        (MvPowerSeries.map ι U.left.f) (MvPowerSeries.map ι U.right.f) := by
  obtain ⟨r,block⟩ := x.contradiction_if_equal y cos D α δ ne eq
  exact (First.germ c).packet_of_failure (First.germ d) M ext ch nul ex along r block

end On
end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
