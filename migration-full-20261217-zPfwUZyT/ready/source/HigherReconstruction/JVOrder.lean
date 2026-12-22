import HigherReconstruction.JVMarked
import HigherReconstruction.IMAR

/-!
The canonical parameter used by the two external comparisons has the required support.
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

local notation "φ₀" => (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M)
local notation "Q₀" => A.pack.chart
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 160000



def supporting : CechSupport.Lift φ₀ Q₀ where
  t := A.variable_origin.choose
  mem := A.variable_origin.choose_spec.1
  marked := A.variable_origin.choose_spec.2

theorem correct_support :
    letI := reducedScalars φ₀ Q₀
    (Module.annihilator R A.pack.R ⊔ Ideal.span {A.supporting.t}).radical =
      (Module.annihilator R A.pack.R ⊔ maximalIdeal R).radical :=
  A.supporting.radical

#print axioms supporting
#print axioms correct_support
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying
