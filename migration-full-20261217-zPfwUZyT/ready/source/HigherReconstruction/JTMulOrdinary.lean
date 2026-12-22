import HigherReconstruction.JTFormula
import HigherReconstruction.PCWordMapMul

/-!
# Agreement with concatenation on the dense algebraic words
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

theorem pack_products (i j : ℕ) (x : F i) (y : F j) :
    c.pack hc i x * c.pack hc j y =
    Single.embed S.data.pointed S.unit c.all_zero (i+j)
      (S.data.pointed.products.mul i j (c.chart hc i x) (c.chart hc j y)) :=
  Subtype.ext (S.data.pointed.products.prod_single i j (c.chart hc i x) (c.chart hc j y))

theorem product_weight (i j : ℕ) (x : Weight X i) (y : Weight X j) :
    c.pack hc (i+j) (μ i j ((ψ).f i x) ((ψ).f j y)) =
    c.pack hc i ((ψ).f i x) * c.pack hc j ((ψ).f j y) := by
  rw [← wordMap_mul,← c.square,← c.square,← c.square]
  exact map_mul c.eval x.val y.val

theorem product_ordinary (i j : ℕ) (x : W i) (y : W j) :
    c.chart hc (i+j) (μ i j ((Words.map R X I).f i x) ((Words.map R X I).f j y)) =
    S.data.pointed.products.mul i j (c.chart hc i ((Words.map R X I).f i x))
      (c.chart hc j ((Words.map R X I).f j y)) := by
  have he := c.product_weight hc i j (normal R X hc i x) (normal R X hc j y)
  have ex := wordMap_normal R X hc I i x
  have ey := wordMap_normal R X hc I j y
  have e₁ := congrArg₂ (fun a b => c.pack hc (i+j) (μ i j a b)) ex ey
  have e₂ := congrArg₂ (fun a b => c.pack hc i a * c.pack hc j b) ex ey
  have e₃ := c.pack_products hc i j ((Words.map R X I).f i x) ((Words.map R X I).f j y)
  exact Single.injective S.data.pointed S.unit c.all_zero (i+j)
    (e₁.symm.trans (he.trans (e₂.trans e₃)))

#print axioms product_ordinary
end Coeff
end HigherReconstruction.PCDual.Joint
