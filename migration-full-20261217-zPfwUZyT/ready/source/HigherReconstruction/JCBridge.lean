import HigherReconstruction.JCAlgebra
import HigherReconstruction.JTBridge

/-!
# Theorem ordinary-completed-bridge with the canonical Λ endpoint

The initial coefficient chart is no longer an input. The starting
pseudocompact algebra in the supplied zigzag is given canonically by
the continuous tests of Λ and its actual algebra structure.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Joint
open HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open HigherReconstruction.PCTensor.Words
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open scoped TensorProduct Classical
universe u
variable {k R Λ : Type u} [Field k] [CommRing R] [Algebra k R]
  [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  {X : HigherReconstruction.HAdjoin.Data k Λ} {I : Ideal R} {S : Ordinary.PC k}

open Ordinary HigherReconstruction.CompletedQuotient Unbounded
open HigherReconstruction.CompletedBarFiniteAdic

namespace Canonical
variable [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]

local notation "𝓂" => IsLocalRing.maximalIdeal R
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 140000

variable (R X)

def start : PC k := by
  letI := finite_complete 𝓂 Λ (IsLocalRing.maximalIdeal_le_jacobson _)
  exact pc 𝓂 X

def presentation : Coeff 𝓂 X (start R X) := by
  letI := finite_complete 𝓂 Λ (IsLocalRing.maximalIdeal_le_jacobson _)
  exact witness 𝓂 X

theorem coefficient_test (a : Λ) (v : Test k R Λ 𝓂) :
    (presentation R X).E a v = v.val a := by
  letI := finite_complete 𝓂 Λ (IsLocalRing.maximalIdeal_le_jacobson _)
  exact value 𝓂 X a v

variable {T : PC k} {U V : Type u} {q : GradedQuiver U V} {e : U}
    (hc : Function.Bijective (scalar R X))
    (p : Raw.Zigzag (Raw.forget (start R X)) (Raw.forget T))
    (model : Path.Model q e T.data.pointed)

def bridge : DG.Zigzag (Source.dg X) (Surviving.deleted model).dg :=
  (presentation R X).bridge hc p model

def cohomology (n : ℤ) :
    (whole (Source.dg X).gr).H n ≃ₗ[k] (whole (Surviving.deleted model).dg.gr).H n :=
  (bridge R X hc p model).equiv n

#print axioms start
#print axioms coefficient_test
#print axioms bridge
#print axioms cohomology
end Canonical
end HigherReconstruction.PCDual.Joint
