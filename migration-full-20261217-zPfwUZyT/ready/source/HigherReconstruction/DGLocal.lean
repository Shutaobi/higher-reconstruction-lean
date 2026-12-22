import HigherReconstruction.DGWeak

/-!
# The only four local associativity diagrams for h-concatenation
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
variable {P : Pieces k}
namespace Products
open Responsive Cell
variable (p : Products P)

structure Adjacent : Prop where
  ddd : ∀ x y z, p.dd.mulTest (p.dd.mulTest x y) z = p.dd.mulTest x (p.dd.mulTest y z)
  ddl : ∀ x y z, p.dl.mulTest (p.dd.mulTest x y) z = p.dl.mulTest x (p.dl.mulTest y z)
  rdd : ∀ x y z, p.rd.mulTest (p.rd.mulTest x y) z = p.rd.mulTest x (p.dd.mulTest y z)
  rdl : ∀ x y z, p.rl.mulTest (p.rd.mulTest x y) z = p.rl.mulTest x (p.dl.mulTest y z)

theorem mul_l (i j : ℕ) (y : P.At j) : Responsive (fun x => p.mul i j x y) :=
  mulL (p.split i j) y

theorem mul_r (i j : ℕ) (x : P.At i) : Responsive (fun y => p.mul i j x y) :=
  mulR (p.split i j) x

namespace Adjacent
variable {p} (a : p.Adjacent)
include a

theorem head_zero (i : ℕ) (x : P.At i) (y : P.D.E) (z : P.L.E) :
    (p.headCut i).mulTest (p.mul i 0 x y) z =
      (p.headCut i).mulTest x (p.dl.mulTest y z) := by
  cases i with
  | zero => exact a.ddl x y z
  | succ i =>
    refine Responsive.dense
      (f:=fun x : Dual k ((P.first i).V ⊗[k] P.R.V) =>
        (p.headCut (i+1)).mulTest (p.mul (i+1) 0 x y) z)
      (g:=fun x => (p.headCut (i+1)).mulTest x (p.dl.mulTest y z))
      ((p.mul_l (i+1) 0 y).then_map (mulL (p.headCut (i+1)) z))
      (mulL (p.headCut (i+1)) (p.dl.mulTest y z)) ?_ x
    intro u v
    dsimp only
    exact (congrArg (fun t => (p.headCut (i+1)).mulTest t z) (p.end_rule i u v y)).trans
      ((p.head_rule i u (p.rd.mulTest v y) z).trans
        ((congrArg (pairing u) (a.rdl v y z)).trans
          (p.head_rule i u v (p.dl.mulTest y z)).symm))

theorem tail_zero (i : ℕ) (x : P.At i) (y z : P.D.E) :
    p.mul i 0 (p.mul i 0 x y) z = p.mul i 0 x (p.dd.mulTest y z) := by
  cases i with
  | zero => exact a.ddd x y z
  | succ i =>
    refine Responsive.dense
      (f:=fun x : Dual k ((P.first i).V ⊗[k] P.R.V) =>
        p.mul (i+1) 0 (p.mul (i+1) 0 x y) z)
      (g:=fun x => p.mul (i+1) 0 x (p.dd.mulTest y z))
      ((p.mul_l (i+1) 0 y).then_map (p.mul_l (i+1) 0 z)) (p.mul_l (i+1) 0 (p.dd.mulTest y z)) ?_ x
    intro u v
    dsimp only
    exact (congrArg (fun t => p.mul (i+1) 0 t z) (p.end_rule i u v y)).trans
      ((p.end_rule i u (p.rd.mulTest v y) z).trans
        ((congrArg (pairing u) (a.rdd v y z)).trans
          (p.end_rule i u v (p.dd.mulTest y z)).symm))

theorem head (i j : ℕ) (x : P.At i) (y : P.At j) (z : P.L.E) :
    (p.headCut (i+j)).mulTest (p.mul i j x y) z =
      (p.middle i j).mulTest x ((p.headCut j).mulTest y z) := by
  cases j with
  | zero => exact a.head_zero i x y z
  | succ j =>
    refine Responsive.dense
      (f:=fun y : Dual k ((P.first j).V ⊗[k] P.R.V) =>
        (p.headCut (i+j.succ)).mulTest (p.mul i (j+1) x y) z)
      (g:=fun y => (p.middle i (j+1)).mulTest x ((p.headCut (j+1)).mulTest y z))
      ((p.mul_r i (j+1) x).then_map (mulL (p.headCut (i+j.succ)) z))
      ((mulL (p.headCut (j+1)) z).then_map (mulR (p.middle i (j+1)) x)) ?_ y
    intro u v
    dsimp only
    exact (congrArg (fun t => (p.headCut (i+j+1)).mulTest t z)
      (p.split_rule i j x u v)).trans
      ((p.head_rule (i+j) ((p.middle i j).mulTest x u) v z).trans
        ((p.middle_rule i j x u (p.rl.mulTest v z)).symm.trans
          (congrArg ((p.middle i (j+1)).mulTest x) (p.head_rule j u v z).symm)))

theorem tail (i j : ℕ) (x : P.At i) (y : P.At j) (z : P.D.E) :
    p.mul (i+j) 0 (p.mul i j x y) z = p.mul i j x (p.mul j 0 y z) := by
  cases j with
  | zero => exact a.tail_zero i x y z
  | succ j =>
    refine Responsive.dense
      (f:=fun y : Dual k ((P.first j).V ⊗[k] P.R.V) =>
        p.mul (i+j.succ) 0 (p.mul i (j+1) x y) z)
      (g:=fun y => p.mul i (j+1) x (p.mul (j+1) 0 y z))
      ((p.mul_r i (j+1) x).then_map (p.mul_l (i+j.succ) 0 z))
      ((p.mul_l (j+1) 0 z).then_map (p.mul_r i (j+1) x)) ?_ y
    intro u v
    dsimp only
    exact (congrArg (fun t => p.mul (i+j+1) 0 t z) (p.split_rule i j x u v)).trans
      ((p.end_rule (i+j) ((p.middle i j).mulTest x u) v z).trans
        ((p.split_rule i j x u (p.rd.mulTest v z)).symm.trans
          (congrArg (p.mul i (j+1) x) (p.end_rule j u v z).symm)))

#print axioms head
#print axioms tail
end Adjacent
end Products
end Pieces

namespace Pointed
variable (D : Pointed A)

theorem adjacent : D.products.Adjacent where
  ddd := by
    intro x y z
    rw [D.prod_dd,D.prod_dd,D.prod_dd,D.prod_dd,D.assoc_mul]
  ddl := by
    intro x y z
    apply D.l.lift_inj
    rw [D.prod_dl,D.prod_dl,D.prod_dl,D.prod_dd,D.assoc_mul]
  rdd := by
    intro x y z
    apply D.r.lift_inj
    rw [D.prod_rd,D.prod_rd,D.prod_rd,D.prod_dd,D.assoc_mul]
  rdl := by
    intro x y z
    apply D.m.lift_inj
    rw [D.prod_rl,D.prod_rl,D.prod_rd,D.prod_dl,D.assoc_mul]

#print axioms adjacent
end Pointed
end HigherReconstruction.PCDual
