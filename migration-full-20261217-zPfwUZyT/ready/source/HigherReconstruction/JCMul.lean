import HigherReconstruction.JCAdic
import HigherReconstruction.JCExtend
import HigherReconstruction.JTTensor
import HigherReconstruction.PCCongruence

/-!
# The actual multiplication of Λ has a continuous predual

R-linearity in each variable gives compatibility with reductions
modulo Iⁿ. The cofinal tensor comparison then supplies a map of test
spaces, linear in the output test.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Joint
open HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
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

open HigherReconstruction.CompletedBarFiniteAdic
open HigherReconstruction.CompletedBarFiniteRingJets
open HigherReconstruction.CompletedBarFiniteModuleJets
namespace Canonical
variable (k R Λ) (I : Ideal R)
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000

def ordinary : Λ⊗[k]Λ →ₗ[k] Λ := TensorProduct.lift (LinearMap.mul k Λ)

local notation "red" => moduleMk k R Λ I
local notation "E" => evaluate k R Λ I
local notation "U" => Test k R Λ I

theorem reduction (n : ℕ) {x y : Λ⊗[k]Λ}
    (he : TensorProduct.map (red n) (red n) x = TensorProduct.map (red n) (red n) y) :
    red n (ordinary k Λ x)=red n (ordinary k Λ y) := by
  refine tensor_congr (moduleMk_surj k R Λ I n) (moduleMk_surj k R Λ I n)
    ((red n).comp (ordinary k Λ)) ((red n).comp (ordinary k Λ)) ?_ he
  intro a b u v hab huv
  exact (quotient_congr k I n ((LinearMap.mul R Λ).flip u) hab).trans
    (quotient_congr k I n (LinearMap.mul R Λ b) huv)


section General
variable {k R Λ I}
  {V : Type u} [AddCommGroup V] [Module k V]
  {f : Λ →ₗ[k] Dual k V} (h : Tests (moduleMk k R Λ I) f)

include h in
theorem predual : ∃ p : V →ₗ[k] V⊗[k]V, ∀ x : Λ⊗[k]Λ,
    transpose p (Tests.join f f x) = f (ordinary k Λ x) := by
  refine ChartTest.pre (h.tensor h) (f.comp (ordinary k Λ)) ?_
  intro t
  obtain ⟨n,hn⟩ := h.read t
  exact ⟨n,fun _ _ hx => hn _ _ (reduction k R Λ I n hx)⟩

def coproduct : V →ₗ[k] V⊗[k]V := Classical.choose (predual h)

theorem product (x y : Λ) :
    transpose (coproduct h) (PCDual.pairing (f x) (f y)) = f (x*y) :=
  Classical.choose_spec (predual h) (x⊗ₜ[k]y)
end General

#print axioms reduction
#print axioms coproduct
#print axioms product
end Canonical
end HigherReconstruction.PCDual.Joint
