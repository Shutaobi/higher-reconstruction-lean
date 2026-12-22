import HigherReconstruction.DGAssoc
import HigherReconstruction.DGBoundary
import HigherReconstruction.DGExternal
import HigherReconstruction.DGGenerate

/-!
# A Leibniz check for all completed words needs only the right generators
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
open Pieces Pieces.Products Pieces.FiniteInput
variable (D : Pointed A)

def Derives (y : D.corners.pieces.Total) : Prop :=
  ∀ x, D.cuts.replaceH (D.products.prod x y) =
    D.products.prod (D.cuts.replaceH x) y +
      D.products.prod (D.corners.pieces.sign x) (D.cuts.replaceH y)

theorem Derives.mul {D : Pointed A} {y z : D.corners.pieces.Total}
    (hy : D.Derives y) (hz : D.Derives z) : D.Derives (D.products.prod y z) := by
  intro x
  rw [←D.prod_assoc,hz,hy,D.products.sign_prod,D.products.prod_add_left,
    D.prod_assoc,D.prod_assoc,D.prod_assoc,add_assoc,hz y,D.products.prod_add_right]

theorem derives_all (hzero : ∀ z, D.Derives (put 0 z)) (hgen : D.Derives D.h)
    (y : D.corners.pieces.Total) : D.Derives y := by
  intro x
  refine D.full_generation
    (fun t z => D.cuts.replaceH (D.products.prod t z))
    (fun t z => D.products.prod (D.cuts.replaceH t) z +
      D.products.prod (D.corners.pieces.sign t) (D.cuts.replaceH z))
    (fun t => (prodR D.products t).comp D.cuts.bounded)
    (fun t => (prodR D.products (D.cuts.replaceH t)).sum
      (D.cuts.bounded.comp (prodR D.products (D.corners.pieces.sign t))))
    (fun t i => D.cuts.family ((Family.single D.corners.pieces i).prodR D.products t))
    (fun t i => ((Family.single D.corners.pieces i).prodR D.products (D.cuts.replaceH t)).add
      ((D.cuts.family (Family.single D.corners.pieces i)).prodR D.products
        (D.corners.pieces.sign t)))
    (fun t z => hzero z t) ?_ x y
  intro i u hu t z
  have hd : D.Derives (put i u) := hu
  exact ((hd.mul hgen).mul (hzero z)) t

theorem derives_zero (z : Dual k V) : D.Derives (put 0 z) := by
  intro x
  have hp : D.products.prod (D.corners.pieces.sign x) (D.cuts.replaceH (put 0 z)) = 0 := by
    rw [D.cuts.on_zero];exact map_zero (D.products.product _)
  rw [hp,add_zero]
  refine ((prodL D.products (put 0 z)).comp D.cuts.bounded).spread
    (D.cuts.bounded.comp (prodL D.products (put 0 z))) ?_ x
  intro i u
  dsimp only
  cases i with
  | zero =>
    rw [D.products.prod_single,D.cuts.on_zero,D.cuts.on_zero]
    exact (map_zero (D.products.product.flip (put 0 z))).symm
  | succ i =>
    rw [D.products.prod_single,D.cuts.on_succ,D.cuts.on_succ,D.products.prod_single]
    exact congrArg (put (P:=D.corners.pieces) i) (D.mixed.rho_end i u z)

#print axioms derives_all
#print axioms derives_zero
end Pointed
end HigherReconstruction.PCDual
