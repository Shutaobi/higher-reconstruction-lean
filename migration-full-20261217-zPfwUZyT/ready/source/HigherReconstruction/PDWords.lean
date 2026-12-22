import HigherReconstruction.PDCanonicalTensor
import HigherReconstruction.PDSuspended
import HigherReconstruction.PDProjected

/-!
# All word lengths for h-invariance, with the true shifts

For q≥1 the qth term is De h (eDe h)^{q−1} eD, interpreted with
completed tensors. The degree bound is proved for these actual
iterated complexes, not introduced as a convergence assumption.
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

structure Cell (k : Type u) [Field k] where
  V : Type u
  [addV : AddCommGroup V]
  [modV : Module k V]
  data : Discrete k V

attribute [instance] Cell.addV Cell.modV

namespace Cell
def of (A : Discrete k V) : Cell k := { V:=V, data:=A }
def join (S T : Cell k) := of (S.data.appendH.tensor T.data)
abbrev E (S : Cell k) := Dual k S.V
abbrev hom (S T : Cell k) := Arrow S.data T.data

def map {S T U X : Cell k} (f : hom S T) (g : hom U X) : hom (join S U) (join T X) :=
  f.appendH.tensor g

theorem map_good {S T U X : Cell k} {f : hom S T} {g : hom U X}
    (hf : f.Good) (hg : g.Good) : (map f g).Good :=
  hf.appendH.tensor hg

theorem join_bound {S : Cell k} (U : Cell k) {q : ℕ} (h : S.data.Bound q) :
    (join S U).data.Bound (q+1) := h.succ.tensor U.data
end Cell

structure Pieces (k : Type u) [Field k] where
  D : Cell k
  L : Cell k
  M : Cell k
  R : Cell k

namespace Pieces

def first (P : Pieces k) : ℕ → Cell k
  | 0 => P.L
  | q+1 => (P.first q).join P.M

def word (P : Pieces k) : ℕ → Cell k
  | 0 => P.D
  | q+1 => (P.first q).join P.R

theorem first_bound (P : Pieces k) (q : ℕ) : (P.first q).data.Bound q := by
  induction q with
  | zero => exact P.L.data.bound_zero
  | succ q ih => exact Cell.join_bound P.M ih

theorem word_bound (P : Pieces k) (q : ℕ) : (P.word q).data.Bound q := by
  cases q with
  | zero => exact P.D.data.bound_zero
  | succ q => exact Cell.join_bound P.R (P.first_bound q)

theorem stop (P : Pieces k) (n : ℤ) (q : ℕ) (h : (-n).toNat < q)
    {x : (P.word q).E} (hx : x ∈ (P.word q).data.pc.C n) : x = 0 :=
  (P.word_bound q).dual (by omega) hx

structure Map (P Q : Pieces k) where
  d : P.D.hom Q.D
  l : P.L.hom Q.L
  m : P.M.hom Q.M
  r : P.R.hom Q.R

namespace Map
variable {P Q : Pieces k} (f : Map P Q)

def first : ∀ q, (P.first q).hom (Q.first q)
  | 0 => f.l
  | q+1 => Cell.map (first q) f.m

def word : ∀ q, (P.word q).hom (Q.word q)
  | 0 => f.d
  | q+1 => Cell.map (f.first q) f.r

structure Good : Prop where
  d : f.d.Good
  l : f.l.Good
  m : f.m.Good
  r : f.r.Good

variable {f}
theorem Good.first (h : f.Good) (q : ℕ) : (f.first q).Good := by
  induction q with
  | zero => exact h.l
  | succ q ih => exact Cell.map_good ih h.m

theorem Good.word (h : f.Good) (q : ℕ) : (f.word q).Good := by
  cases q with
  | zero => exact h.d
  | succ q => exact Cell.map_good (h.first q) h.r
end Map
end Pieces

variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

structure Corners (A : Discrete k V) where
  de : Idem A
  ede : Idem A
  ed : Idem A

namespace Corners
variable (P : Corners A) (Q : Corners B) (F : Arrow A B)
def pieces : Pieces k :=
  ⟨Cell.of A, Cell.of P.de.range, Cell.of P.ede.range, Cell.of P.ed.range⟩

def map : Pieces.Map P.pieces Q.pieces :=
  ⟨F, P.de.corner Q.de F, P.ede.corner Q.ede F, P.ed.corner Q.ed F⟩

structure Commutes : Prop where
  de : P.de.Commutes Q.de F
  ede : P.ede.Commutes Q.ede F
  ed : P.ed.Commutes Q.ed F

theorem map_good (h : P.Commutes Q F) (hf : F.Good) : (P.map Q F).Good :=
  ⟨hf, Idem.good h.de hf, Idem.good h.ede hf, Idem.good h.ed hf⟩

theorem word_quasi (h : P.Commutes Q F) (hf : F.Good) (q : ℕ) :
    QuasiIso (((P.map Q F).word q).pc) :=
  (P.map_good Q F h hf).word q

#print axioms word_quasi
#print axioms Pieces.stop
end Corners
end HigherReconstruction.PCDual

