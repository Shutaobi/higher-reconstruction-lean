import HigherReconstruction.JTWord
import HigherReconstruction.JTTopology

/-!
# Canonical homeomorphism on the h-adjoined word spaces, all lengths

It identifies every ordinary coefficient tensor with the corresponding
iterated weak-dual pairing, with Λ itself at weight zero.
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


variable [IsAdicComplete I Λ] (hc : Function.Bijective (scalar R X))
local notation "F" => Finished R X I

def display (R : Type u) [CommRing R] [Algebra k R] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : HigherReconstruction.HAdjoin.Data k Λ) (I : Ideal R) [IsAdicComplete I Λ] (n : ℕ) :
    Display (fun j => reduce R X I j n) (view R X I n) :=
  ⟨out_eq R X I n,out_add R X I n,out_smul R X I n⟩

def chart (n : ℕ) : F n ≃ₗ[k] (S.data.first.word n).E :=
  (display R X I n).iso (c.word_tests hc n)

theorem chart_put (n : ℕ) (x : W n) :
    c.chart hc n ((view R X I n).put x) = c.word n x :=
  (display R X I n).iso_put (c.word_tests hc n) x

theorem chart_map (n : ℕ) (x : W n) :
    c.chart hc n ((Words.map R X I).f n x) = c.word n x := by
  rw [← put_eq,c.chart_put]

theorem chart_zero (a : Λ) : c.chart hc 0 a = c.E a := c.chart_put hc 0 a

theorem chart_cont (n : ℕ) :
    @Continuous _ _ (topology R X I n) (weak k (S.data.first.word n).V) (c.chart hc n) :=
  (display R X I n).continuous (c.word_tests hc n)

theorem chart_inverse (n : ℕ) :
    @Continuous _ _ (weak k (S.data.first.word n).V) (topology R X I n) (c.chart hc n).symm :=
  (display R X I n).inverse (c.word_tests hc n)

include c hc in
theorem determine {Z : Type u} [AddCommGroup Z] [Module k Z]
    (n : ℕ) (p q : F n → Dual k Z)
    (hp : @Continuous _ _ (topology R X I n) (weak k Z) p)
    (hq : @Continuous _ _ (topology R X I n) (weak k Z) q)
    (h : ∀ x : W n, p ((Words.map R X I).f n x)=q ((Words.map R X I).f n x))
    (x : F n) : p x=q x := by
  apply (display R X I n).ext (c.word_tests hc n) hp hq _ x
  intro a
  rw [put_eq,h]

#print axioms chart
#print axioms chart_cont
#print axioms chart_inverse
#print axioms determine
end Coeff
end HigherReconstruction.PCDual.Joint
