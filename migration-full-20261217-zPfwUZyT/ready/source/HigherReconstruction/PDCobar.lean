import HigherReconstruction.PDInvariant
import HigherReconstruction.PDNatural
import HigherReconstruction.PDCoassoc
import HigherReconstruction.PDSquare

/-!
# Four ordinary corner coproducts give all the h-replacement maps

These are transposes of the degree-zero completed products at the
four possible adjacent corners. The differential on all word lengths
is constructed here, including the base edge D → De h eD on tests.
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

open Edge

structure Cuts (P : Pieces k) where
  d : Arrow P.D.data (P.L.data.tensor P.R.data)
  l : Arrow P.L.data (P.L.data.tensor P.M.data)
  m : Arrow P.M.data (P.M.data.tensor P.M.data)
  r : Arrow P.R.data (P.M.data.tensor P.R.data)
  assocD : Coassoc d l r
  assocL : Coassoc l l m
  assocM : Coassoc m m m
  assocR : Coassoc r m r

namespace Cuts
variable (a : Cuts P)

def branch : ∀ q, Edge (P.first q).data (P.first (q+1)).data
  | 0 => Edge.insert a.l
  | q+1 => push (branch q) (Edge.insert a.m)

def next : ∀ q, Edge (P.word q).data (P.word (q+1)).data
  | 0 => Edge.insert a.d
  | q+1 => push (a.branch q) (Edge.insert a.r)

theorem branch_square (q : ℕ) :
    ∀ x, (a.branch (q+1)).e ((a.branch q).e x) = 0 := by
  induction q with
  | zero => exact insert_square a.assocL
  | succ q ih =>
    exact push_square (a.branch q) (Edge.insert a.m) (Edge.insert a.m) ih
      (insert_square a.assocM)

theorem next_square (q : ℕ) :
    ∀ x, (a.next (q+1)).e ((a.next q).e x) = 0 := by
  cases q with
  | zero => exact insert_square a.assocD
  | succ q =>
    exact push_square (a.branch q) (Edge.insert a.m) (Edge.insert a.r)
      (a.branch_square q) (insert_square a.assocR)

def faces : Faces P where
  δ q := transpose (a.next q).e
  shift q := (a.next q).dual_shift
  anti q := (a.next q).dual_anti
  sq := by
    intro q l;ext x
    change l ((a.next (q+1)).e ((a.next q).e x)) = 0
    rw [a.next_square,map_zero]

theorem faces_continuous (q : ℕ) :
    @Continuous _ _ (weak k (P.word (q+1)).V) (weak k (P.word q).V) (a.faces.δ q) :=
  transpose_continuous _

variable (b : Cuts Q) (f : Map P Q)

structure Preserves : Prop where
  d : ∀ x, (f.l.tensor f.r).f (a.d.f x) = b.d.f (f.d.f x)
  l : ∀ x, (f.l.tensor f.m).f (a.l.f x) = b.l.f (f.l.f x)
  m : ∀ x, (f.m.tensor f.m).f (a.m.f x) = b.m.f (f.m.f x)
  r : ∀ x, (f.m.tensor f.r).f (a.r.f x) = b.r.f (f.r.f x)

variable {a b f}
theorem Preserves.branch (h : a.Preserves b f) (q : ℕ) :
    Edge.Natural (a.branch q) (b.branch q) (f.first q) (f.first (q+1)) := by
  induction q with
  | zero => exact insert_natural f.l f.l f.m a.l b.l h.l
  | succ q ih =>
    exact push_natural (s:=f.first q) (t:=f.m) (v:=f.m) ih
      (insert_natural f.m f.m f.m a.m b.m h.m)

theorem Preserves.next (h : a.Preserves b f) (q : ℕ) :
    Edge.Natural (a.next q) (b.next q) (f.word q) (f.word (q+1)) := by
  cases q with
  | zero => exact insert_natural f.d f.l f.r a.d b.d h.d
  | succ q =>
    exact push_natural (s:=f.first q) (t:=f.m) (v:=f.r) (h.branch q)
      (insert_natural f.r f.m f.r a.r b.r h.r)

theorem Preserves.natural (h : a.Preserves b f) : f.Natural a.faces b.faces := by
  intro q l;ext x
  exact congrArg l ((h.next q x).symm)

theorem Preserves.quasi (h : a.Preserves b f) (hf : f.Good) :
    QuasiIso (Map.chain h.natural) := Map.total_quasi _ hf

#print axioms faces
#print axioms Preserves.quasi
end Cuts
end Pieces
end HigherReconstruction.PCDual

