import HigherReconstruction.D5GeoOrbitGerm
/-! The enhanced/geometric input on one side, with no relation assumed
between the two fibres. Its Γ is evaluated on the actual residue field
object of R_c. -/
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
variable [Fact (Height.Serre (Formal.S K))]
variable {T S base} {M : Morse K} {B : Cat.Perfect.{0,1} K}
  {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} K}
  (a : T.Side base) (b : S.Side base)

structure On (a : T.Side base) (M : Morse K) (B : Cat.Perfect.{0,1} K)
    (P : PointRecovery.Morita.Hoch.Panels.{0,0,1} K) where
  geometry : Geometric B a.nccr
  r : Cat.Rep K (Local.BaseRing c) geometry.sg.O
  g : r.Geometry geometry.sg.G
      (geometry.Γ (Local.BaseRing c ⧸ IsLocalRing.maximalIdeal (Local.BaseRing c)))
  split : Cat.SplitFrame P ((First.germ c).split M) geometry.sg
      (geometry.Γ (Local.BaseRing c ⧸ IsLocalRing.maximalIdeal (Local.BaseRing c)))

namespace On
variable {a b} (x : On a M B P) (y : On b M B P)

abbrev closed :=
  Cat.closedWorld x.geometry.sg (x.geometry.Γ
    (Local.BaseRing c ⧸ IsLocalRing.maximalIdeal (Local.BaseRing c)))

/-- These are the full and closed enhanced paths, the marked full
zigzag, and the split point. A mere bare graded comparison would not
suffice. -/
def Output {R : Type} [Ring R] [Algebra K R]
    (α : T.Ordinary ≃ₐ[K] R) (δ : S.Ordinary ≃ₐ[K] R) (β : R ≃ₐ[K] R) : Prop :=
    (∃ z : COS.Zigzag T.Q S.Q,
      ∀ v, δ (fullH0 S.W (z.equiv 0 v)) = β (α (fullH0 T.W v))) ∧
      Nonempty (Cat.Path x.geometry.sg y.geometry.sg) ∧
      Nonempty (Cat.Path x.closed y.closed) ∧ (First.germ c).ReadPoint (First.germ d) M

end On
end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
