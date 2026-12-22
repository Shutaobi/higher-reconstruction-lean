import HigherReconstruction.INMark
import HigherReconstruction.INStable
import HigherReconstruction.IKReady

/-!
# One-side comparison data, with no independent basis, duality chart, odd module, or period unit as input
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)


open ResidueDual ResidueDual.Series Fibre Fibre.Frame Odd
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

namespace Order
variable (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R]
  [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M]
  (G : A.Model)

local notation "φ₀" => (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M)
local notation "Q₀" => A.pack.chart
set_option maxRecDepth 14000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

open HHBarMap HHBarMap.DGSide PeriodFold MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

/-- Individual comparison inputs at the given order and the given
matrix factorization. The period unit, ordinary mark, and all chart
data are deliberately absent. -/
structure Side where
  transfer : letI := A.active; NCCR.Transfer (presentation ((C R M).data k))
  bcl : letI := A.active; NCCR.Restriction (presentation ((C R M).data k)) ((C R M).read k)
  L : AlgebraDG k
  booth : Booth (full ((C R M).data k)) L
  path : COS.Zigzag (Roll.L k G.F) L
  marked : A.Over G path booth
  ar : A.ARAt G
  ld : A.LDAt

namespace Side
variable {A G} (i : A.Side G)

def comparisons : A.ComparisonsAt := by
  letI := A.active
  exact
    { transfer := i.transfer
      bcl := i.bcl
      L := i.L
      booth := i.booth
      period := (A.orbit G i.path).reverse }

theorem inverse_period :
    letI := A.active
    cls i.L (-2) i.comparisons.period.x =
      i.path.equiv (-2) ((Roll.classesE k G.F (i:=-2) rfl).q (G.F.unity k)) :=
  A.negative G i.path

theorem direct_period :
    letI := A.active
    cls i.L 2 i.comparisons.period.y =
      i.path.equiv 2 ((Roll.classesE k G.F (i:=2) rfl).q (G.F.unity k)) :=
  A.positive G i.path

theorem label (x : COS.H (full ((C R M).data k)) 0) :
    (Standard.actual (T:=R) (M:=M) k).symm (fullH0 ((C R M).data k) x) =
      (A.point G i.path).label (i.booth.xi.onH 0 x) :=
  (A.over_iff G i.path i.booth).mp i.marked x

#print axioms comparisons
#print axioms inverse_period
#print axioms direct_period
#print axioms label
end Side
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

