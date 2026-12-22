import HigherReconstruction.JURecover
import HigherReconstruction.IMAR

/-!
Place the completed duality at the very same Ext² in the two named citations.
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

abbrev completedAt := CompletedLD.Input φ₀ Q₀ A.res A.hull

def toCitation : A.completedAt ≃ A.LDAt := CompletedLD.equivalent

def fromCompleted (ar : A.ARAt G) (d : A.completedAt) :
    G.U.IWInput φ₀ Q₀ A.res :=
  A.actualInput G ar (A.toCitation d)

theorem completed_hull (ar : A.ARAt G) (d : A.completedAt) :
    (A.fromCompleted G ar d).seed = A.hull.seed := rfl

theorem completed_composite (ar : A.ARAt G) (d : A.completedAt)
    (v : Through.StableHom R M G.U.syz) :
    (A.fromCompleted G ar d).ld ((A.fromCompleted G ar d).iw v) =
      d.duality (AdicCompletion.of (maximalIdeal R) (ExtTarget φ₀ Q₀)
        ((ar (A.reduction G)).iw v)) := rfl

#print axioms completedAt
#print axioms toCitation
#print axioms fromCompleted
#print axioms completed_hull
#print axioms completed_composite
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying
