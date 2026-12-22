import HigherReconstruction.JTMulOrdinary
import HigherReconstruction.JTBinDense

/-!
# Compatibility with multiplication on arbitrary completed words

The initial adic product, defined by lifting two simultaneous jets, is
the completed concatenation product in weak-dual word coordinates.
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
local notation "ψ" => wordMap R X hc I

local notation "μ" => multiply R X I hc

theorem products (i j : ℕ) (x : F i) (y : F j) :
    c.chart hc (i+j) (μ i j x y) = S.data.pointed.products.mul i j
      (c.chart hc i x) (c.chart hc j y) := by
  refine Display.binary (display R X I i) (c.word_tests hc i)
    (display R X I j) (c.word_tests hc j)
    (fun a b => c.chart hc (i+j) (μ i j a b))
    (S.data.pointed.products.mul i j) ?_ ?_ ?_ ?_ x y
  · letI := topology R X I i
    letI := topology R X I j
    letI := topology R X I (i+j)
    letI := weak k (S.data.first.word (i+j)).V
    exact (c.chart_cont hc (i+j)).comp (multiply_continuous R X I hc i j)
  · exact Responsive.mulL (S.data.pointed.products.split i j)
  · exact Responsive.mulR (S.data.pointed.products.split i j)
  · intro a b
    let p := fun x y => c.chart hc (i+j) (μ i j x y)
    let q := fun x y => S.data.pointed.products.mul i j (c.chart hc i x) (c.chart hc j y)
    have hp := congrArg₂ p (put_eq R X I i a) (put_eq R X I j b)
    have hq := congrArg₂ q (put_eq R X I i a) (put_eq R X I j b)
    exact hp.trans ((c.product_ordinary hc i j a b).trans hq.symm)

theorem multiply_words (i j : ℕ) (x : F i) (y : F j) :
    c.pack hc (i+j) (μ i j x y) = c.pack hc i x * c.pack hc j y := by
  exact (congrArg (Single.embed S.data.pointed S.unit c.all_zero (i+j))
    (c.products hc i j x y)).trans (c.pack_products hc i j x y).symm

#print axioms products
#print axioms multiply_words
end Coeff
end HigherReconstruction.PCDual.Joint
