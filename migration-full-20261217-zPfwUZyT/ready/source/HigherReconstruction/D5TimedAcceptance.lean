import HigherReconstruction.D5GeoPointCorollary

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
 

universe z
variable {k' : Type} [Field k'] [CharZero k'] {Z : Type z} [Field Z] [LinearOrder Z]
  {μ : ContactFormal.HKR.CF.Laurent.Angle.Star.Analytic Z k'}

namespace Timed
variable (u : T.Timed base) (v : S.Timed base)
    (serre : Height.Serre (Formal.S K)) (iw : NCCR.IW.Criterion K)
    (x : On (u.side serre iw) M B P) (y : On (v.side serre iw) M B P)
    (cos : COS.HasEnvelope (u.side serre iw).nccr.transfer.M
      (u.side serre iw).nccr.transfer.m)
    (p : PointTools c M μ)

include x y cos p in
theorem check_final_calls {F : Type} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (ne : c ≠ d) :
    (u.side serre iw).MarkedSeparation (v.side serre iw) ∧
    (∀ i, T.transport S base (T.s.vertex i) = S.s.vertex i) ∧
    (∀ n, T.transport S base ((scalarAt c T.M t)^(3+n)) = (scalarAt d S.M t)^(3+n)) :=
  ⟨u.first_postnikov v serre iw x y cos p inj roots cb euler ne,
    T.transport_vertex S base, T.transport_powers S base⟩

end Timed
#print axioms Timed.check_final_calls
#check First.PointTools.reflect
#check MarkedData.On.literal
end MarkedData
end Disk
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
