import HigherReconstruction.JTEnds

/-!
# The ordinary word maps by pairing its successive actual coefficients

The tensor tests are in the precise left-associated word spaces of
the weak-dual h construction. The reductions are the original simultaneous
adic reductions of the two-sided tensor, not a choice of finite rectangles.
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

namespace Coeff
variable (c : Coeff I X S)
local notation "T" => Term k R (N R X)
local notation "B" => Two k R (N R X) (M R X)
local notation "W" => Append.Term Λ B
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000


def first : ∀ q : ℕ, T q →ₗ[k] (S.data.first.first q).E
  | 0 => c.l
  | q+1 => Tests.join (first q) c.m

def word : ∀ n : ℕ, W n →ₗ[k] (S.data.first.word n).E
  | 0 => c.E.toLinearMap
  | q+1 => Tests.join (c.first q) c.r

theorem first_pair (q : ℕ) (x : T q) (y : R) :
    c.first (q+1) (x⊗ₜ[k]y) = PCDual.pairing (c.first q x) (c.m y) := rfl

theorem word_pair (q : ℕ) (x : T q) (y : M R X) :
    c.word (q+1) (x⊗ₜ[k]y) = PCDual.pairing (c.first q x) (c.r y) := rfl

variable (hc : Function.Bijective (scalar R X))
include hc

theorem first_tests (q : ℕ) :
    Tests (J:=fun j => Left k R (N R X) I q j)
      (fun j => mapTerm (quotientArrow k R (N R X) I j) q) (c.first q) := by
  induction q with
  | zero => exact c.l_test
  | succ q ih => exact ih.tensor (c.m_test hc)

theorem word_tests (n : ℕ) :
    Tests (J:=fun j => Words.Jet R X I j n) (fun j => reduce R X I j n) (c.word n) := by
  cases n with
  | zero => exact c.tests
  | succ q => exact (c.first_tests hc q).tensor c.r_test

#print axioms first_tests
#print axioms word_tests
end Coeff
end HigherReconstruction.PCDual.Joint
