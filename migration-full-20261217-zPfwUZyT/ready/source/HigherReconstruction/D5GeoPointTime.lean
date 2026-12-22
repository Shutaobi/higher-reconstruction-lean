import HigherReconstruction.D5GeoPointActual
import HigherReconstruction.D5GeoKernelLine
import HigherReconstruction.JYRead
/-!
# The D₅ side read through one marked Čech parameter

The degree-three comparison and local duality use the very same built injective
hull. Only the citation on the completed module is supplied. In particular the
comparison with the MF chart is not an input and the parameter is not chosen
anew on the second pass from the bar class.
-/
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



structure Timed where
  transfer : NCCR.Transfer (presentation T.W)
  bcl : bclInput T.W
  L : AlgebraDG K
  booth : Booth T.Q L
  path : T.Path base L
  over : (T.showModel base path).Over booth (T.canon base)
  ar : T.AR base
  dual : T.TimeStacks base

namespace Timed
variable {T S base} (z : T.Timed base)
  (serre : Height.Serre (Formal.S K)) (iw : NCCR.IW.Criterion K)

def categorical : T.Categorical base where
  transfer := z.transfer
  bcl := z.bcl
  L := z.L
  booth := z.booth
  path := z.path
  over := z.over
  ar := z.ar
  ld := T.timeLD base z.dual

def side : T.Side base := z.categorical.side serre iw

theorem same_hull (c : K) : timeHull c = hull c := rfl

theorem same_seed : (z.side serre iw).ld.seed = (hull c).seed := rfl

theorem marked :
    (z.side serre iw).nccr.booth = z.booth ∧
    (z.side serre iw).nccr.period.x = (T.showModel base z.path).period.y ∧
    (z.side serre iw).nccr.period.y = (T.showModel base z.path).period.x ∧
    (∀ i, T.α base (Standard.actual K (T.s.vertex i)) =
      Disk.vertex (Weyl.diskArc (0:K)) i) :=
  z.categorical.track serre iw

theorem prescribed :
    (z.side serre iw).ld = T.timeLD base z.dual ∧
    T.cited base (z.side serre iw).ar (z.side serre iw).ld =
      T.timeCited base z.ar z.dual :=
  ⟨rfl,rfl⟩

open PeifferBar.Adjoined.Modifying IsLocalRing
local notation "q₀" => build (Disk.separated c)

/-- The parameter in the actual duality of this Side is the element obtained
from t in H_c; the same φ reads the support quotient and every Čech slot. -/
theorem slot (v : Fibre.Frame.ExtTarget (T.chosen base).φ q₀) :
    letI := Fibre.Frame.reducedScalars (T.chosen base).φ q₀
    ∀ (n : ℕ) (x : Red K (Disk.Quot c)),
      (z.side serre iw).ld.ld v (Parameter.slot (k:=K) n x) =
        ((T.timeLift base).applyCitation (hull c) z.dual).duality
          (AdicCompletion.of (maximalIdeal (Local.BaseRing c))
            (Fibre.Frame.ExtTarget (T.chosen base).φ q₀) v)
          (CechSupport.Loc.layer (Local.time c) (Red K (Disk.Quot c)) n x) :=
  T.time_slot base z.dual v

/-- No recalibration of the ordinary coefficient when passing to the
kernel of the chosen Peiffer boundary. -/
theorem kernel (s : (balanced T.W).Choice) (x : LinearMap.ker (balanced T.W).bd) :
    ((z.side serre iw).coefficient s).omega x =
      (T.duality base z.path z.ar (T.timeLD base z.dual)).omega
        ((z.side serre iw).readOdd x) :=
  (z.side serre iw).coefficient_eq s x

theorem line :
    ((z.side serre iw).chosenLine :
      Set (FixedPhi.Ordinary.HH (diskPack (0:K)).chart.actions 3)) =
      (T.markedPack base).chart.phiStar (diskPack (0:K)).chart (T.α base) 3 ''
        (T.markedPack base).chart.canonicalCyclic
          (((z.side serre iw).coefficient T.sectionChoice).coefficients.cycle T.sectionChoice) :=
  (z.side serre iw).initial (diskPack (0:K)) (T.α base)

#print axioms kernel
#print axioms line
#print axioms categorical
#print axioms side
#print axioms same_hull
#print axioms same_seed
#print axioms marked
#print axioms prescribed
#print axioms slot
end Timed
end MarkedData
end Disk
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
