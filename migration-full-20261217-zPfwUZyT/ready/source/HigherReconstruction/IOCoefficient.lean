import HigherReconstruction.IOSide

/-!
# Read both balanced-kernel actions via the same actual odd cohomology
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

namespace Side
variable {A G} (i : A.Side G)
  (s : (balanced ((C R M).data k)).Choice)

def odd :
    LinearMap.ker (balanced ((C R M).data k)).bd ≃ₗ[k] ((A.orbit G i.path).folded (A.point G i.path)).B := by
  letI := A.active
  exact BarRead.folded ((C R M).data k) i.booth (A.orbit G i.path) (A.point G i.path)

def coefficient :
    ResidueDual.Chart.Duality A.pack.chart A.geometricChart
      (pull (Standard.actual (T:=R) (M:=M) k) (Kernel.actions s)) := by
  letI := A.active
  exact BarRead.preimage ((C R M).data k) i.booth (A.orbit G i.path) (A.point G i.path)
    (Standard.actual (T:=R) (M:=M) k).symm s (A.folded G i.path i.ar i.ld) i.label

theorem same_omega (x : LinearMap.ker (balanced ((C R M).data k)).bd) :
    (i.coefficient s).omega x = (A.folded G i.path i.ar i.ld).omega (i.odd x) := rfl

theorem same_relabel (x : LinearMap.ker (balanced ((C R M).data k)).bd) :
    ((i.coefficient s).relabel (Standard.actual (T:=R) (M:=M) k)).omega x =
      (A.folded G i.path i.ar i.ld).omega (i.odd x) := rfl

theorem same_hull : (i.coefficient s).seed = A.hull.seed := rfl

#print axioms odd
#print axioms coefficient
#print axioms same_omega
#print axioms same_relabel
#print axioms same_hull
end Side
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

