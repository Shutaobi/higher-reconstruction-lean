import HigherReconstruction.PCDGFamily
import HigherReconstruction.PCWordMapMul
import HigherReconstruction.PCCompletedDifferential

/-!
# The completed h-word algebra

All coefficient completions occur in individual homogeneous terms.
The packaged total will therefore be the direct sum over these terms,
not a ring of infinite series in h.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HigherReconstruction.HAdjoin
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open HigherReconstruction.CompletedBarAugmentedCone
open HigherReconstruction.CompletedBarFlatComplex
open HigherReconstruction.CompletedBarFiniteAdic
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) {Λ : Type u}
  [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  (X : Data k Λ)

local notation "T" => Term k R (N R X)
local notation "B" => Two k R (N R X) (M R X)
local notation "W" => Append.Term Λ B

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1800000

variable (I : Ideal R) [IsAdicComplete I Λ]
local notation "F" => Finished R X I

variable (hc : Function.Bijective (scalar R X))
local notation "μ" => multiply R X I hc
local notation "D₁" => completedD R X I
local notation "J" => lift_multiply R X I hc

def algebraFamily : Family k where
  A := F
  add := finished_add R X I
  mod := finished_mod R X I
  unit := (1 : Λ)
  op := bilinear R X I hc
  left := one_multiply R X I hc
  right := multiply_one R X I hc
  assoc := multiply_assoc R X I hc
  d := stepD R X I
  square := completedD_sq R X I
  dRight := d_multiply_zero R X I hc
  dLeft := d_zero_multiply R X I hc
  dBoth := d_multiply R X I hc

abbrev AlgebraTotal := (algebraFamily R X I hc).Total

def incl (n : ℕ) : F n →ₗ[k] AlgebraTotal R X I hc :=
  (algebraFamily R X I hc).inc n

theorem incl_one : incl R X I hc 0 (1 : Λ) = 1 :=
  (algebraFamily R X I hc).inc_unit

theorem incl_mul (n m : ℕ) (u : F n) (v : F m) :
    incl R X I hc n u * incl R X I hc m v = incl R X I hc (n+m) (μ n m u v) :=
  (algebraFamily R X I hc).inc_mul n m u v

def coeff : Λ →ₐ[k] AlgebraTotal R X I hc :=
  AlgHom.ofLinearMap (incl R X I hc 0) (incl_one R X I hc)
    (fun a b => (congrArg (incl R X I hc 0) (multiply_zero R X I hc a b).symm).trans
      (incl_mul R X I hc 0 0 a b).symm)

#print axioms algebraFamily
#print axioms incl_mul
#print axioms coeff
end HigherReconstruction.PCTensor.Words
