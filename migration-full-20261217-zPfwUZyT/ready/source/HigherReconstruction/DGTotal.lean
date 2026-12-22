import HigherReconstruction.DGGlue
import HigherReconstruction.DGInduct

/-!
# Leibniz and associativity of the completed h-adjoined dg algebra

This is an identity on arbitrary series with the involution sigma,
and thus with the usual Koszul sign on all homogeneous series.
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

theorem replace_h : D.cuts.replaceH D.h = D.eWord := by
  exact (D.cuts.on_succ 0 D.hWord).trans
    (congrArg (put (P:=D.corners.pieces) 0) D.h_face)

theorem derives_h : D.Derives D.h := by
  intro x
  rw [D.replace_h]
  refine ((prodL D.products D.h).comp D.cuts.bounded).spread
    ((D.cuts.bounded.comp (prodL D.products D.h)).sum
      (D.corners.pieces.sign_local.comp (prodL D.products D.eWord))) ?_ x
  intro i u
  dsimp only
  rw [D.append_h,D.cuts.on_succ,D.corners.pieces.sign_put]
  cases i with
  | zero =>
    have hz : D.products.prod 0 D.h = 0 := map_zero (D.products.product.flip D.h)
    rw [D.cuts.on_zero,hz,zero_add (D.products.prod _ _),eWord,D.products.prod_single]
    exact congrArg (put (P:=D.corners.pieces) 0) (D.glue_zero u)
  | succ i =>
    rw [D.cuts.on_succ,D.append_h,eWord,D.products.prod_single]
    exact (congrArg (put (P:=D.corners.pieces) (i+1)) (D.glue_succ i u)).trans
      (map_add _ _ _)

theorem replacement_prod (x y : D.corners.pieces.Total) :
    D.cuts.replaceH (D.products.prod x y) =
      D.products.prod (D.cuts.replaceH x) y +
      D.products.prod (D.corners.pieces.sign x) (D.cuts.replaceH y) :=
  D.derives_all D.derives_zero D.derives_h y x

theorem full_leibniz (x y : D.corners.pieces.Total) :
    D.bar.d (D.products.prod x y) =
      D.products.prod (D.bar.d x) y +
      D.products.prod (D.corners.pieces.sign x) (D.bar.d y) :=
  D.cuts.leibniz (p:=D.products) D.replacement_prod x y

theorem leibniz {n : ℤ} {x : D.corners.pieces.Total} (hx : x ∈ D.bar.C n)
    (y : D.corners.pieces.Total) :
    D.bar.d (D.products.prod x y) =
      D.products.prod (D.bar.d x) y + Discrete.parity k n • D.products.prod x (D.bar.d y) := by
  rw [D.full_leibniz,D.corners.pieces.sign_grade hx,D.products.prod_smul_left]

#print axioms derives_h
#print axioms full_leibniz
#print axioms leibniz
end Pointed
end HigherReconstruction.PCDual
