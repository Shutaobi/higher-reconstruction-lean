import HigherReconstruction.PDClosed
import HigherReconstruction.PDWords

/-!
# One continuous dg multiplication and one closed idempotent

Multiplication is specified via its transpose on tests. Associativity
is only required for the actual product on completed elements, not as
pre-given identities on all corner tensor powers. No unit is needed.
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

variable {X Y T : Type u}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

variable {D : Discrete k X} {E : Discrete k Y} {L : Discrete k T}


structure Pointed (A : Discrete k V) where
  p : Arrow A (A.tensor A)
  a : Closed A
  assoc : ∀ x y z, p.mulTest (p.mulTest x y) z = p.mulTest x (p.mulTest y z)
  idem : p.mulTest a.e a.e = a.e

namespace Pointed

variable (D : Pointed A)

def e := D.a.e
def mul := D.p.mulTest

theorem assoc_mul (x y z : Dual k V) : D.mul (D.mul x y) z = D.mul x (D.mul y z) :=
  D.assoc x y z

theorem ee : D.mul D.e D.e = D.e := D.idem

def left : Arrow A A := (D.a.left A).comp D.p
def right : Arrow A A := (D.a.right A).comp D.p
def both : Arrow A A := D.left.comp D.right

theorem left_eq (x : Dual k V) : D.left.pc.f x = D.mul D.e x := by
  change D.p.pc.f ((D.a.left A).pc.f x) = _
  rw [D.a.left_pc]; rfl

theorem right_eq (x : Dual k V) : D.right.pc.f x = D.mul x D.e := by
  change D.p.pc.f ((D.a.right A).pc.f x) = _
  rw [D.a.right_pc]; rfl

theorem both_eq (x : Dual k V) : D.both.pc.f x = D.mul (D.mul D.e x) D.e := by
  change D.right.pc.f (D.left.pc.f x) = _
  rw [D.left_eq,D.right_eq]

def projector (s : Arrow A A) (h : ∀ x, s.pc.f (s.pc.f x) = s.pc.f x) : Idem A where
  toArrow := s
  idem := by
    intro x;apply separated (k:=k);intro l
    exact LinearMap.congr_fun (h l) x

def de : Idem A := projector D.right (by
  intro x;rw [D.right_eq,D.right_eq,D.assoc_mul,D.ee])

def ed : Idem A := projector D.left (by
  intro x;rw [D.left_eq,D.left_eq,← D.assoc_mul,D.ee])

def ede : Idem A := projector D.both (by
  intro x
  rw [D.both_eq,D.both_eq,← D.assoc_mul D.e (D.mul D.e x) D.e,
    ← D.assoc_mul D.e D.e x,D.ee,D.assoc_mul _ D.e D.e,D.ee])

def corners : Corners A := ⟨D.de,D.ede,D.ed⟩

variable (E : Pointed B) (F : Arrow A B)

structure Hom : Prop where
  mult : ∀ x y, D.mul (F.pc.f x) (F.pc.f y) = F.pc.f (E.mul x y)
  vertex : D.e = F.pc.f E.e

theorem projections (h : D.Hom E F) : D.corners.Commutes E.corners F := by
  constructor
  · apply Idem.commutes_of_pc;intro l
    change D.right.pc.f (F.pc.f l) = F.pc.f (E.right.pc.f l)
    rw [D.right_eq,E.right_eq,h.vertex,h.mult]
  · apply Idem.commutes_of_pc;intro l
    change D.both.pc.f (F.pc.f l) = F.pc.f (E.both.pc.f l)
    rw [D.both_eq,E.both_eq,h.vertex,h.mult,h.mult]
  · apply Idem.commutes_of_pc;intro l
    change D.left.pc.f (F.pc.f l) = F.pc.f (E.left.pc.f l)
    rw [D.left_eq,E.left_eq,h.vertex,h.mult]

#print axioms projections
#print axioms corners
end Pointed
end HigherReconstruction.PCDual

