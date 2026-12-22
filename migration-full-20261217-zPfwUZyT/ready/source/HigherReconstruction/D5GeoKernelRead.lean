import HigherReconstruction.D5GeoOrbitFrame
import HigherReconstruction.D5GeoKernelOrbits
import HigherReconstruction.D5GeoRankRecover
/-! Pass directly from the *same* marked K-line to the split point.
There is no choice of a second Cech chart or of additional lifts. -/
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

include cos in
theorem read_marked (β : R ≃ₐ[K] R) :
    First.move D β (a.line D α) = b.line D δ ↔ x.Output y α δ β := by
  constructor
  · intro h
    have z := (a.over_iff b cos D α δ β).mp h
    obtain ⟨v⟩ := x.geometry.enhanced.full_path y.geometry.enhanced z
    exact ⟨(a.marked_iff b cos D α δ β).mp h,⟨v⟩,
      (First.germ c).read_full (First.germ d) M x.split y.split x.g y.g base v⟩
  · exact fun r => (a.marked_iff b cos D α δ β).mpr r.1

include x y cos in
theorem contradiction_if_equal (ne : c ≠ d) (eq : a.orbit D α = b.orbit D δ) :
    (First.germ c).ReadPoint (First.germ d) M ∧
      ¬ (First.germ c).ResidualContact (First.germ d) M := by
  obtain ⟨β,h⟩ := (First.family_eq D).mp eq
  have r := ((x.read_marked y cos D α δ β).mp h).2.2.2
  exact ⟨r,fun ct => ne ((First.residual_parameters M base).mp ct)⟩

include x y cos in
theorem orbit_separates
    (bridge : (First.germ c).ReadPoint (First.germ d) M →
      (First.germ c).ResidualContact (First.germ d) M)
    (eq : a.orbit D α = b.orbit D δ) : c = d := by
  by_contra ne
  obtain ⟨r,refutes⟩ := x.contradiction_if_equal y cos D α δ ne eq
  exact refutes (bridge r)

include x y cos in
theorem disjoint
    (bridge : (First.germ c).ReadPoint (First.germ d) M →
      (First.germ c).ResidualContact (First.germ d) M)
    (ne : c ≠ d) : Disjoint (a.orbit D α) (b.orbit D δ) :=
  (First.family_disjoint D).mpr fun mem =>
    ne (x.orbit_separates y cos D α δ bridge ((First.family_eq D).mpr mem))

end On
end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
