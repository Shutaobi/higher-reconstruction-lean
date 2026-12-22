import HigherReconstruction.DGFace

/-!
# Terminal h-replacement commutes with right multiplication

These are identities of maps on completed tensor powers. The proof
uses weak pairing extension twice, not a finite rank assumption.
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
open Responsive
variable {P : Pieces k} {a : Cuts P} {p : Products P}

theorem Products.mul_sub (i j : ℕ) (x y : P.At i) (z : P.At j) :
    p.mul i j (x-y) z = p.mul i j x z - p.mul i j y z :=
  (p.split i j).sub_left x y z

theorem Products.head_sub (i : ℕ) (x y : P.At i) (z : P.L.E) :
    (p.headCut i).mulTest (x-y) z =
      (p.headCut i).mulTest x z - (p.headCut i).mulTest y z :=
  (p.headCut i).sub_left x y z

namespace Cuts.Mixed
variable (h : a.Mixed p)
include h

theorem word (i : ℕ) (x : (P.first i).E) (y : P.R.E) (z : P.D.E) :
    a.rho i (pairing x (p.rd.mulTest y z)) =
      p.mul i 0 (a.rho i (pairing x y)) z := by
  cases i with
  | zero =>
    rw [a.rho_zero,a.rho_zero]
    exact h.drd _ y z
  | succ i =>
    refine Responsive.dense
      (f:=fun x : Dual k ((P.first i).V ⊗[k] P.M.V) =>
        a.rho (i+1) (pairing x (p.rd.mulTest y z)))
      (g:=fun x => p.mul (i+1) 0 (a.rho (i+1) (pairing x y)) z)
      ((pairL (p.rd.mulTest y z)).then_map (pre (a.next (i+1)).e))
      (((pairL y).then_map (pre (a.next (i+1)).e)).then_map (p.mul_l (i+1) 0 z)) ?_ x
    intro u v
    dsimp only
    rw [a.rho_step i u v (p.rd.mulTest y z),a.rho_step i u v y,
      p.mul_sub (i+1) 0,p.end_rule i _ y z,p.end_rule i _ _ z,h.mrd]

theorem first (i : ℕ) (x : (P.first i).E) (y : P.R.E) (z : P.L.E) :
    a.beta i (pairing x (p.rl.mulTest y z)) =
      (p.headCut i).mulTest (a.rho i (pairing x y)) z := by
  cases i with
  | zero =>
    rw [a.beta_zero,a.rho_zero]
    exact h.drl _ y z
  | succ i =>
    refine Responsive.dense
      (f:=fun x : Dual k ((P.first i).V ⊗[k] P.M.V) =>
        a.beta (i+1) (pairing x (p.rl.mulTest y z)))
      (g:=fun x => (p.headCut (i+1)).mulTest (a.rho (i+1) (pairing x y)) z)
      ((pairL (p.rl.mulTest y z)).then_map (pre (a.branch (i+1)).e))
      (((pairL y).then_map (pre (a.next (i+1)).e)).then_map (mulL (p.headCut (i+1)) z)) ?_ x
    intro u v
    dsimp only
    rw [a.beta_step i u v (p.rl.mulTest y z),a.rho_step i u v y,
      p.head_sub (i+1),p.head_rule i _ y z,p.head_rule i _ _ z,h.mrl]

theorem rho_end (i : ℕ) (x : P.At (i+1)) (z : P.D.E) :
    a.rho i (p.mul (i+1) 0 x z) = p.mul i 0 (a.rho i x) z := by
  refine Responsive.dense
    (f:=fun x : Dual k ((P.first i).V ⊗[k] P.R.V) => a.rho i (p.mul (i+1) 0 x z))
    (g:=fun x => p.mul i 0 (a.rho i x) z)
    ((p.mul_l (i+1) 0 z).then_map (pre (a.next i).e))
    ((pre (a.next i).e).then_map (p.mul_l i 0 z)) ?_ x
  intro u v
  exact (congrArg (a.rho i) (p.end_rule i u v z)).trans (h.word i u v z)

theorem beta_head (i : ℕ) (x : P.At (i+1)) (z : P.L.E) :
    a.beta i ((p.headCut (i+1)).mulTest x z) =
      (p.headCut i).mulTest (a.rho i x) z := by
  refine Responsive.dense
    (f:=fun x : Dual k ((P.first i).V ⊗[k] P.R.V) =>
      a.beta i ((p.headCut (i+1)).mulTest x z))
    (g:=fun x => (p.headCut i).mulTest (a.rho i x) z)
    ((mulL (p.headCut (i+1)) z).then_map (pre (a.branch i).e))
    ((pre (a.next i).e).then_map (mulL (p.headCut i) z)) ?_ x
  intro u v
  exact (congrArg (a.beta i) (p.head_rule i u v z)).trans (h.first i u v z)

#print axioms rho_end
#print axioms beta_head
end Cuts.Mixed
end Pieces
end HigherReconstruction.PCDual
