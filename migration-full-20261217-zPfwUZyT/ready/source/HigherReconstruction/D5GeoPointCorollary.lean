import HigherReconstruction.D5GeoPointWitness

/-!
# First Postnikov separation in the original ordinary labels

One residue-point comparison from each actual marked side. Equal HH³
orbits would yield a *specific* signed comparison at width thirteen.
The only angular hypotheses are recorded in PointTools, not a residual
contact implication. No third syzygy bound, no replacement duality, and
no unmarked identification of H⁰ are inputs.
-/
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

universe z
variable {k' : Type} [Field k'] [CharZero k'] {Z : Type z} [Field Z] [LinearOrder Z]
  {μ : ContactFormal.HKR.CF.Laurent.Angle.Star.Analytic Z k'}

namespace On
variable {a b} (x : On a M B P) (y : On b M B P)
    (cos : COS.HasEnvelope a.nccr.transfer.M a.nccr.transfer.m)
    (p : PointTools c M μ)

include x y cos p in
theorem separate {F : Type} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (ne : c ≠ d) :
    a.MarkedSeparation b := by
  have bridge : (First.germ c).ReadPoint (First.germ d) M →
      (First.germ c).ResidualContact (First.germ d) M := p.reflect
  obtain ⟨same,t,s,dis,_,empty⟩ :=
    x.last_corollary y cos (diskPack (0:K)) (T.α base) (S.α base)
      inj roots cb euler bridge ne
  exact ⟨same,t,s,dis,fun β h => ne (x.literal y cos p β h).2.2.2.2,
    empty,x.failure y cos same bridge ne⟩
end On

namespace Timed
variable (u : T.Timed base) (v : S.Timed base)
    (serre : Height.Serre (Formal.S K)) (iw : NCCR.IW.Criterion K)
    (x : On (u.side serre iw) M B P) (y : On (v.side serre iw) M B P)
    (cos : COS.HasEnvelope (u.side serre iw).nccr.transfer.M
      (u.side serre iw).nccr.transfer.m)
    (p : PointTools c M μ)

include x y cos p in
theorem first_postnikov {F : Type} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (ne : c ≠ d) :
    (u.side serre iw).MarkedSeparation (v.side serre iw) :=
  x.separate y cos p inj roots cb euler ne

end Timed
#print axioms On.separate
#print axioms Timed.first_postnikov
end MarkedData
end Disk
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
