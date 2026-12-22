import HigherReconstruction.INModel
import HigherReconstruction.IMAR

/-!
# The actual odd-folded pairing for the same unrolling and its value on every odd cycle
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
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 160000

open HHBarMap HHBarMap.DGSide PeriodFold MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
variable {L : AlgebraDG k} (z : COS.Zigzag (Roll.L k G.F) L)

variable (ar : A.ARAt G) (ld : A.LDAt)

def folded :
    ResidueDual.Chart.Duality A.pack.chart A.geometricChart
      ((A.orbit G z).folded (A.point G z)).actions :=
  G.U.foldedDuality (Graded.path z) φ₀ Q₀ A.res (A.actualInput G ar ld)

theorem folded_value (x : G.F.ZU k) :
    (A.folded G z ar ld).booth
      ((Roll.models ((G.U.even k).transport φ₀) (Graded.path z)).odd.q x) =
      Through.descend (G.U.oddAct G.U.opposite x) :=
  G.U.folded_rep (Graded.path z) φ₀ Q₀ A.res (A.actualInput G ar ld) x

theorem folded_ext (x : G.F.ZU k) :
    (A.folded G z ar ld).ld ((A.folded G z ar ld).iw
      ((A.folded G z ar ld).booth
      ((Roll.models ((G.U.even k).transport φ₀) (Graded.path z)).odd.q x))) =
      ld.duality ((ar (A.reduction G)).iw (Through.descend (G.U.oddAct G.U.opposite x))) := by
  rw [A.folded_value]
  rfl

#print axioms folded
#print axioms folded_value
#print axioms folded_ext
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

