import HigherReconstruction.IMLocal
import HigherReconstruction.ILFrame
import HigherReconstruction.ILParameter
import HigherReconstruction.IJIW

/-!
# The reduced dual and concrete slots of the two external duality statements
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

/-- Unlike the general Chart.Duality field, the source is the actual
syzygy stable Hom and the target is Ext² on the reduced algebra. -/
abbrev ARAt := G.U.AR φ₀ Q₀
abbrev LDAt := LD φ₀ Q₀ A.res A.hull
abbrev geometricChart := supportChart φ₀ Q₀ A.res

theorem reduction : G.U.ReducedDual φ₀ Q₀ := by
  obtain ⟨t,ht,e⟩ := A.variable_origin
  exact G.U.reducedDual φ₀ Q₀ t ht e

def actualInput (ar : A.ARAt G) (ld : A.LDAt) :
    G.U.IWInput φ₀ Q₀ A.res :=
  G.U.byCitations φ₀ Q₀ A.res (A.four_three G.U) (A.reduction G) ar ld.calculated

theorem same_hull (ar : A.ARAt G) (ld : A.LDAt) :
    (A.actualInput G ar ld).seed = A.hull.seed := rfl

theorem composite (ar : A.ARAt G) (ld : A.LDAt)
    (v : Through.StableHom R M G.U.syz) :
    (A.actualInput G ar ld).ld ((A.actualInput G ar ld).iw v) =
      ld.duality ((ar (A.reduction G)).iw v) := rfl

#print axioms ARAt
#print axioms LDAt
#print axioms geometricChart
#print axioms reduction
#print axioms actualInput
#print axioms same_hull
#print axioms composite
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

