import HigherReconstruction.DGFamily
import HigherReconstruction.DGSign
import HigherReconstruction.DGFace

/-!
# Separation of the two differentials on the completed product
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

namespace Pieces
open Products
variable {P : Pieces k}
namespace Cuts
variable (a : Cuts P)

def replaceH : Module.End k P.Total :=
  LinearMap.pi (fun i => (a.rho i).comp (LinearMap.proj (i+1)))

theorem replacement (x : P.Total) (i : ℕ) :
    a.replaceH x i = a.rho i (x (i+1)) := rfl

theorem total_d (x : P.Total) : a.faces.d x = P.internal x + a.replaceH x := rfl

theorem bounded : FiniteInput a.replaceH where
  additive := map_add _
  bound := by
    intro n
    refine ⟨n+1,?_⟩
    intro x y h i hi
    rw [replacement,replacement,h (i+1) (by omega)]

theorem family {f : Dual k V → P.Total} (hf : Family f) : Family (fun x => a.replaceH (f x)) :=
  fun i => (hf (i+1)).then_map (Responsive.pre (a.next i).e)

theorem on_zero (x : P.D.E) : a.replaceH (put 0 x) = 0 := by
  funext i
  rw [a.replacement,put_other 0 (i+1) (by omega),map_zero];rfl

theorem on_succ (i : ℕ) (x : P.At (i+1)) :
    a.replaceH (put (i+1) x) = put i (a.rho i x) := by
  funext j;rw [a.replacement]
  by_cases h : i=j
  · subst j;rw [put_apply,put_apply]
  · rw [put_other (i+1) (j+1) (by omega),put_other i j h,map_zero]

theorem leibniz {p : Products P} (h : ∀ x y, a.replaceH (p.prod x y) =
    p.prod (a.replaceH x) y + p.prod (P.sign x) (a.replaceH y)) (x y : P.Total) :
    a.faces.d (p.prod x y) = p.prod (a.faces.d x) y + p.prod (P.sign x) (a.faces.d y) := by
  rw [a.total_d,a.total_d,a.total_d,p.internal_prod,h,p.prod_add_left,p.prod_add_right,
    add_add_add_comm]

#print axioms on_succ
#print axioms leibniz
end Cuts
end Pieces
end HigherReconstruction.PCDual
