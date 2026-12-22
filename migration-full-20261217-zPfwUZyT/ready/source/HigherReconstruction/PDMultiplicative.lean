import HigherReconstruction.PDAdjacent
import HigherReconstruction.PDConvolution
import HigherReconstruction.PDDegTensor
import HigherReconstruction.PDFiniteWeights

/-!
# The completed h-invariance map preserves concatenation

On the actual product of completed word spaces, the multiplication
is the antidiagonal convolution of the projected adjacent coefficient
products. No choice of homotopy inverse enters the induced map.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

namespace AlgebraData

variable (D : AlgebraData A)

def concatenate : D.first.Total →ₗ[k] D.first.Total →ₗ[k] D.first.Total :=
  D.pointed.products.product

theorem concatenate_degree {n m : ℤ} {x y : D.first.Total}
    (hx : x∈D.bar.C n) (hy : y∈D.bar.C m) :
    D.concatenate x y ∈ D.bar.C (n+m) :=
  D.pointed.products.prod_grade hx hy

theorem single_rule (i j : ℕ) (x : D.first.At i) (y : D.first.At j) :
    D.concatenate (Pieces.Products.put i x) (Pieces.Products.put j y) =
      Pieces.Products.put (i+j) (D.pointed.products.mul i j x y) :=
  D.pointed.products.prod_single i j x y

namespace Hom
variable {D : AlgebraData A} {E : AlgebraData B} (t : Hom D E)

theorem preserves_product (x y : E.first.Total) :
    t.induced.f (E.concatenate x y) = D.concatenate (t.induced.f x) (t.induced.f y) :=
  (D.pointed.preserves_products E.pointed t.arrow t.multiplicative).product x y

theorem multiplicative_quasi (h : QuasiIso t.f) :
    QuasiIso t.induced ∧
      (∀ x y, t.induced.f (E.concatenate x y) = D.concatenate (t.induced.f x) (t.induced.f y)) ∧
      (∀ x : E.first.Total, t.induced.f x 0 = t.f.f (x 0)) :=
  ⟨t.completed_h_invariance h,t.preserves_product,t.weight_zero⟩

#print axioms multiplicative_quasi
#print axioms concatenate_degree
#print axioms single_rule
end Hom
end AlgebraData
end HigherReconstruction.PCDual

