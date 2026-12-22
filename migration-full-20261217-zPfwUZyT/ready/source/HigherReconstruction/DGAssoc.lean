import HigherReconstruction.DGLocal
import HigherReconstruction.DGWindow

/-!
# Associativity of the actual completed h-word convolution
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

theorem Cell.MatchAt.transR {S : ℕ → Cell k} {i j : ℕ} {x : (S i).E} {y z : (S j).E}
    (h : Cell.MatchAt S i j x z) (he : y=z) : Cell.MatchAt S i j x y := he.symm ▸ h

namespace Pieces
variable {P : Pieces k}
namespace Products
open Responsive Cell
variable (p : Products P)

namespace Adjacent
variable {p} (a : p.Adjacent)
include a

theorem middle (i j l : ℕ) (x : P.At i) (y : P.At j) (z : (P.first l).E) :
    MatchAt P.first (i+j+l) (i+(j+l))
      ((p.middle (i+j) l).mulTest (p.mul i j x y) z)
      ((p.middle i (j+l)).mulTest x ((p.middle j l).mulTest y z)) := by
  induction l with
  | zero => exact MatchAt.same.mpr (a.head i j x y z)
  | succ l ih =>
    refine MatchAt.dense (S:=P.first) (i:=i+j+l.succ) (j:=i+(j+l.succ))
      (f:=fun z : Dual k ((P.first l).V ⊗[k] P.M.V) =>
        (p.middle (i+j) (l+1)).mulTest (p.mul i j x y) z)
      (g:=fun z => (p.middle i (j+l.succ)).mulTest x ((p.middle j (l+1)).mulTest y z))
      (Nat.add_assoc _ _ _)
      (mulR (p.middle (i+j) (l+1)) (p.mul i j x y))
      ((mulR (p.middle j (l+1)) y).then_map (mulR (p.middle i (j+l.succ)) x)) ?_ z
    intro u v
    dsimp only
    rw [p.middle_rule (i+j) l (p.mul i j x y) u v,p.middle_rule j l y u v]
    have eq := p.middle_rule i (j+l) x ((p.middle j l).mulTest y u) v
    exact ((ih u).next (U:=P.first) (fun _ w => pairing w v)).transR eq

theorem assoc (i j l : ℕ) (x : P.At i) (y : P.At j) (z : P.At l) :
    MatchAt P.word (i+j+l) (i+(j+l))
      (p.mul (i+j) l (p.mul i j x y) z)
      (p.mul i (j+l) x (p.mul j l y z)) := by
  cases l with
  | zero => exact MatchAt.same.mpr (a.tail i j x y z)
  | succ l =>
    refine MatchAt.dense (S:=P.word) (i:=i+j+l.succ) (j:=i+(j+l.succ))
      (f:=fun z : Dual k ((P.first l).V ⊗[k] P.R.V) =>
        p.mul (i+j) (l+1) (p.mul i j x y) z)
      (g:=fun z => p.mul i (j+l.succ) x (p.mul j (l+1) y z))
      (Nat.add_assoc _ _ _)
      (p.mul_r (i+j) (l+1) (p.mul i j x y))
      ((p.mul_r j (l+1) y).then_map (p.mul_r i (j+l.succ) x)) ?_ z
    intro u v
    dsimp only
    rw [p.split_rule (i+j) l (p.mul i j x y) u v,p.split_rule j l y u v]
    have eq := p.split_rule i (j+l) x ((p.middle j l).mulTest y u) v
    exact ((a.middle i j l x y u).next (U:=P.word) (fun _ w => pairing w v)).transR eq

theorem single (i j l : ℕ) (x : P.At i) (y : P.At j) (z : P.At l) :
    p.prod (p.prod (put i x) (put j y)) (put l z) =
      p.prod (put i x) (p.prod (put j y) (put l z)) := by
  rw [p.prod_single,p.prod_single,p.prod_single,p.prod_single]
  exact (a.assoc i j l x y z).apply (fun n x => put (P:=P) n x)

open FiniteInput

theorem full (x y z : P.Total) : p.prod (p.prod x y) z = p.prod x (p.prod y z) := by
  refine ((prodL p y).comp (prodL p z)).spread (prodL p (p.prod y z)) ?_ x
  intro i u
  refine ((prodR p (put i u)).comp (prodL p z)).spread
    ((prodL p z).comp (prodR p (put i u))) ?_ y
  intro j v
  refine (prodR p (p.prod (put i u) (put j v))).spread
    ((prodR p (put j v)).comp (prodR p (put i u))) ?_ z
  intro l w
  exact a.single i j l u v w

#print axioms full
end Adjacent
end Products
end Pieces

theorem Pointed.prod_assoc (D : Pointed A) (x y z : D.corners.pieces.Total) :
    D.products.prod (D.products.prod x y) z = D.products.prod x (D.products.prod y z) :=
  D.adjacent.full x y z

#print axioms Pointed.prod_assoc
end HigherReconstruction.PCDual
