import HigherReconstruction.JXCite
import HigherReconstruction.JVOrder
import HigherReconstruction.JUOrder

/-!
The actual comparison on the chosen order: the local duality class is evaluated on
a genuine fraction, after the given Auslander-Reiten map and completion on Ext².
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



abbrev stacksAt := A.supporting.Stacks A.hull

def completedOfStacks (s : A.stacksAt) : A.completedAt :=
  (A.supporting.applyCitation A.hull s).completed A.res

def fromStacks (ar : A.ARAt G) (s : A.stacksAt) :
    G.U.IWInput φ₀ Q₀ A.res :=
  A.fromCompleted G ar (A.completedOfStacks s)

theorem stacks_hull (ar : A.ARAt G) (s : A.stacksAt) :
    (A.fromStacks G ar s).seed = A.hull.seed := rfl

theorem stacks_composite (ar : A.ARAt G) (s : A.stacksAt)
    (v : Through.StableHom R M G.U.syz) :
    letI := reducedScalars φ₀ Q₀
    ∀ (n : ℕ) (x : A.pack.R),
      (A.fromStacks G ar s).ld ((A.fromStacks G ar s).iw v) (Parameter.slot (k:=k) n x) =
        (A.supporting.applyCitation A.hull s).duality
          (AdicCompletion.of (maximalIdeal R) (ExtTarget φ₀ Q₀)
            ((ar (A.reduction G)).iw v)) (CechSupport.Loc.layer A.supporting.t A.pack.R n x) := by
  letI := reducedScalars φ₀ Q₀
  intro n x
  exact (A.supporting.applyCitation A.hull s).fraction A.res ((ar (A.reduction G)).iw v) n x

#print axioms stacksAt
#print axioms completedOfStacks
#print axioms fromStacks
#print axioms stacks_hull
#print axioms stacks_composite
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying
