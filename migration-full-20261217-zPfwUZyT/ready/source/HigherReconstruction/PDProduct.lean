import HigherReconstruction.PDBinNatural

/-!
# Concatenation by h-count

The only cuts used are D·D→D, D·De→De, eD·D→eD and eD·De→eDe.
The other maps are obtained by extending those adjacent products
to the entire completed word tensor, not only to finite-rank words.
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

namespace Pieces
variable {P Q : Pieces k}

open Arrow

structure Products (P : Pieces k) where
  dd : Arrow P.D.data (P.D.data.tensor P.D.data)
  dl : Arrow P.L.data (P.D.data.tensor P.L.data)
  rd : Arrow P.R.data (P.R.data.tensor P.D.data)
  rl : Arrow P.M.data (P.R.data.tensor P.L.data)

namespace Products
variable (p : Products P)
def headCut : ∀ i, Arrow (P.first i).data ((P.word i).data.tensor P.L.data)
  | 0 => p.dl
  | i+1 => pre (P.first i).data p.rl

def endCut : ∀ i, Arrow (P.word i).data ((P.word i).data.tensor P.D.data)
  | 0 => p.dd
  | i+1 => pre (P.first i).data p.rd

def middle (i : ℕ) : ∀ j, Arrow (P.first (i+j)).data
    ((P.word i).data.tensor (P.first j).data)
  | 0 => p.headCut i
  | j+1 => post (middle i j) P.M.data

def split (i : ℕ) : ∀ j, Arrow (P.word (i+j)).data
    ((P.word i).data.tensor (P.word j).data)
  | 0 => p.endCut i
  | j+1 => post (p.middle i j) P.R.data

def mul (i j : ℕ) (x : P.At i) (y : P.At j) : P.At (i+j) :=
  (p.split i j).mulTest x y

theorem dd_rule (x y : P.D.E) : p.mul 0 0 x y = p.dd.mulTest x y := rfl

theorem head_rule (i : ℕ) (x : (P.first i).E) (y : P.R.E) (z : P.L.E) :
    (p.headCut (i+1)).mulTest (pairing x y) z = pairing x (p.rl.mulTest y z) :=
  pre_product (P.first i).data p.rl x y z

theorem end_rule (i : ℕ) (x : (P.first i).E) (y : P.R.E) (z : P.D.E) :
    p.mul (i+1) 0 (pairing x y) z = pairing x (p.rd.mulTest y z) :=
  pre_product (P.first i).data p.rd x y z

theorem middle_rule (i j : ℕ) (x : P.At i) (y : (P.first j).E) (z : P.M.E) :
    (p.middle i (j+1)).mulTest x (pairing y z) =
      pairing ((p.middle i j).mulTest x y) z :=
  post_product (p.middle i j) P.M.data x y z

theorem split_rule (i j : ℕ) (x : P.At i) (y : (P.first j).E) (z : P.R.E) :
    p.mul i (j+1) x (pairing y z) = pairing ((p.middle i j).mulTest x y) z :=
  post_product (p.middle i j) P.R.data x y z

variable (q : Products Q) (f : Map P Q)
structure Preserves : Prop where
  dd : Binary p.dd q.dd f.d f.d f.d
  dl : Binary p.dl q.dl f.l f.d f.l
  rd : Binary p.rd q.rd f.r f.r f.d
  rl : Binary p.rl q.rl f.m f.r f.l

namespace Preserves
variable {p q f} (h : p.Preserves q f)
include h
theorem head (i : ℕ) : Binary (p.headCut i) (q.headCut i) (f.first i) (f.word i) f.l := by
  cases i with
  | zero => exact h.dl
  | succ i => exact h.rl.prepend (f.first i)

theorem tail (i : ℕ) : Binary (p.endCut i) (q.endCut i) (f.word i) (f.word i) f.d := by
  cases i with
  | zero => exact h.dd
  | succ i => exact h.rd.prepend (f.first i)

theorem middle (i j : ℕ) : Binary (p.middle i j) (q.middle i j)
    (f.first (i+j)) (f.word i) (f.first j) := by
  induction j with
  | zero => exact h.head i
  | succ j ih => exact ih.append f.m

theorem split (i j : ℕ) : Binary (p.split i j) (q.split i j)
    (f.word (i+j)) (f.word i) (f.word j) := by
  cases j with
  | zero => exact h.tail i
  | succ j => exact (h.middle i j).append f.r

theorem mul (i j : ℕ) (x : Q.At i) (y : Q.At j) :
    (f.word (i+j)).pc.f (q.mul i j x y) =
      p.mul i j ((f.word i).pc.f x) ((f.word j).pc.f y) :=
  ((h.split i j).mult x y).symm

#print axioms mul
end Preserves
end Products
end Pieces
end HigherReconstruction.PCDual

