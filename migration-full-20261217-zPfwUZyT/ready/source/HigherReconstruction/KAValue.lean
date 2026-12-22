import HigherReconstruction.KAPack

/-!
# Evaluate the coefficient at an actual denominator, on every odd cycle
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


namespace ActualInputs
variable {A G} (i : A.ActualInputs G)
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 360000

abbrev mf := Roll.models ((G.U.even k).transport φ₀) (Graded.path i.path)

abbrev pairing := A.folded G i.path i.ar i.unmarked.ld

theorem exact_slot (y : G.F.ZU k) :
    letI := reducedScalars φ₀ Q₀
    ∀ (n : ℕ) (a : A.pack.R),
      Omega.unwrap (i.pairing.omega (i.mf.odd.q y)) (Parameter.slot (k:=k) n a) =
      A.hull.seed.ell
        ((A.supporting.applyCitation A.hull i.dual).duality
          (AdicCompletion.of (maximalIdeal R) (ExtTarget φ₀ Q₀)
            ((i.ar (A.reduction G)).iw (Through.descend (G.U.oddAct G.U.opposite y))))
          (CechSupport.Loc.layer A.supporting.t A.pack.R n a)) := by
  letI := reducedScalars φ₀ Q₀
  intro n a
  refine (i.pairing.evaluate (i.mf.odd.q y) (Parameter.slot (k:=k) n a)).trans ?_
  change A.hull.seed.ell (i.pairing.ld (i.pairing.iw (i.pairing.booth (i.mf.odd.q y)))
    (Parameter.slot (k:=k) n a)) = _
  rw [show i.pairing.booth (i.mf.odd.q y) = _ from
    A.folded_value G i.path i.ar i.unmarked.ld y]
  exact congrArg A.hull.seed.ell (A.stacks_composite G i.ar i.dual
    (Through.descend (G.U.oddAct G.U.opposite y)) n a)

#print axioms mf
#print axioms pairing
#print axioms exact_slot
end ActualInputs
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying
