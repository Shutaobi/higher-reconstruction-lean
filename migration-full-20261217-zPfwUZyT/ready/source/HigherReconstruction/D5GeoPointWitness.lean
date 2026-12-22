import HigherReconstruction.D5GeoPointTime
import HigherReconstruction.D5GeoKernelFailure
import HigherReconstruction.D5GeoPointTrace

/-!
Extract both the marked paths and the pointed graph data from the very
same Peiffer comparison. No contact implication, unmarked replacement
or second calibration of H⁰ may be supplied here.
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
theorem literal (β : Quot (0:K) ≃ₐ[K] Quot (0:K))
    (h : First.move (diskPack (0:K)) β a.chosenLine = b.chosenLine) :
    x.Output y (T.α base) (S.α base) β ∧ OddRead c d M ∧
      PointTools.Trace c d M μ ∧ (First.germ c).ResidualContact (First.germ d) M ∧ c = d := by
  have h₀ := (x.read_marked y cos (diskPack (0:K)) (T.α base) (S.α base) β).mp h
  have r := h₀.2.2.2
  have rr := (odd_read_iff M).mp r
  have ct := p.reflect r
  exact ⟨h₀,rr,p.single r,ct,(residual_parameters M base).mp ct⟩

end On

namespace Side
variable {a b}

/-- The ordinary label through the disk at zero is literal in all three
occurrences: the two HH³ orbits, the no-β statement, and the failed
Peiffer zigzag with the induced degree −1 map of the *same* g. -/
def MarkedSeparation (a : T.Side base) (b : S.Side base) : Prop :=
  let D := diskPack (0:K)
  a.Same b ∧
  (∀ γ : T.Ordinary ≃ₐ[K] Quot (0:K),
    a.orbit D (T.α base) = a.orbit D γ) ∧
  (∀ γ : S.Ordinary ≃ₐ[K] Quot (0:K),
    b.orbit D (S.α base) = b.orbit D γ) ∧
  Disjoint (a.orbit D (T.α base)) (b.orbit D (S.α base)) ∧
  (∀ β : Quot (0:K) ≃ₐ[K] Quot (0:K), First.move D β a.chosenLine ≠ b.chosenLine) ∧
  IsEmpty (COS.Zigzag T.Q S.Q) ∧
  ∃ g, a.Witness b g ∧ IsEmpty (COS.Zigzag (window T.W) (window S.W)) ∧
    ¬ windowBoth T.W S.W ((T.α base).trans (S.α base).symm)
      (BarRead.moveOdd T.W S.W g)
end Side
#print axioms On.literal
#print axioms Side.MarkedSeparation
end MarkedData
end Disk
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
