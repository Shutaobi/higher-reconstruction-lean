import HigherReconstruction.D5GeoOrbitFrame

/-! The fixed comparison on the actual four-variable germs. The
implication to the two split models is internal. Equality of their
formal residual equations up to contact is *not* presumed here. -/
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


namespace On
variable {a b} (x : On a M B P) (y : On b M B P) (p : T.Cycle) (q : S.Cycle)
  (cos : COS.HasEnvelope a.nccr.transfer.M a.nccr.transfer.m)
  {R : Type} [Ring R] [Algebra K R] (D : Pack K R)
  (α : T.Ordinary ≃ₐ[K] R) (δ : S.Ordinary ≃ₐ[K] R)

include cos in
theorem result (β : R ≃ₐ[K] R) :
    First.move D β (p.κ D α) = q.κ D δ ↔ x.Output y α δ β := by
  rw [←SetLike.coe_set_eq,First.move_carrier,p.carrier,q.carrier]
  exact First.point (First.germ c) (First.germ d) M T.singularLocus S.singularLocus
    p.dual q.dual a.nccr b.nccr base cos x.geometry y.geometry x.g y.g x.split y.split
    p.rep q.rep D α δ β

include x y cos in
theorem obstruction (ne : c ≠ d) (h : q.κ D δ ∈ First.family D (p.κ D α)) :
    (First.germ c).ReadPoint (First.germ d) M ∧
      ¬ (First.germ c).ResidualContact (First.germ d) M := by
  obtain ⟨β,hβ⟩ := h
  have r := ((x.result y p q cos D α δ β).mp hβ).2.2.2
  exact ⟨r,fun ct => ne (First.read_distinguish M r base ct)⟩

include x y cos in
theorem distinct (ne : c ≠ d)
    (bridge : (First.germ c).ReadPoint (First.germ d) M →
      (First.germ c).ResidualContact (First.germ d) M) :
    q.κ D δ ∉ First.family D (p.κ D α) := by
  intro h
  obtain ⟨reading,obstructs⟩ := x.obstruction y p q cos D α δ ne h
  exact obstructs (bridge reading)

include x y cos in
theorem combined {F : Type} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (ne : c ≠ d)
    (bridge : (First.germ c).ReadPoint (First.germ d) M →
      (First.germ c).ResidualContact (First.germ d) M) :
    a.Same b ∧ q.κ (T.zeroChart base) (S.α base) ∉
      First.family (T.zeroChart base) (p.κ (T.zeroChart base) (T.α base)) :=
  ⟨a.same b inj roots cb euler,
    x.distinct y p q cos (T.zeroChart base) (T.α base) (S.α base) ne bridge⟩

end On
end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
