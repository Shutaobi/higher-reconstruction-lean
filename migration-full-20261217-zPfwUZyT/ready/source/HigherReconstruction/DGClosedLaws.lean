import HigherReconstruction.DGFunctor
import HigherReconstruction.DGPathUnit

/-!
# Multiplication, differential and unit laws in completed coordinates

The product here is defined on the ambient product of *all* degrees.
It restricts to the graded algebra, since products of homogeneous
families have their specified degree.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {A : Discrete k V} {B : Discrete k W} {C : Discrete k X}

namespace Pointed
variable (D : Pointed A)

theorem dg_laws (u : D.UnitAt) :
    (∀ x, D.products.prod u.lift x = x) ∧
    (∀ x, D.products.prod x u.lift = x) ∧
    u.lift ∈ D.bar.C 0 ∧ D.bar.d u.lift = 0 ∧
    (∀ x y z, D.products.prod (D.products.prod x y) z =
      D.products.prod x (D.products.prod y z)) ∧
    (∀ x, D.bar.d (D.bar.d x) = 0) ∧
    (∀ i j x y, x ∈ D.bar.C i → y ∈ D.bar.C j → D.products.prod x y ∈ D.bar.C (i+j)) ∧
    (∀ n x, x ∈ D.bar.C n → ∀ y,
      D.bar.d (D.products.prod x y) =
        D.products.prod (D.bar.d x) y + Discrete.parity k n • D.products.prod x (D.bar.d y)) :=
  ⟨u.lift_left,u.lift_right,u.lift_grade,u.lift_closed,D.prod_assoc,D.bar.sq,
    fun _ _ _ _ hx hy => D.products.prod_grade hx hy,fun _ _ hx => D.leibniz hx⟩

#print axioms dg_laws
end Pointed
end HigherReconstruction.PCDual
