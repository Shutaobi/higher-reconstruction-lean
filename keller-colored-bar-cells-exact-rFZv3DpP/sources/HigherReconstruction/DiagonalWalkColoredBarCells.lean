import HigherReconstruction.DiagonalWalkRecursion

/-! # Literal finite input-bar cells on an arbitrary dg table

These cells encode insertion of suspended b₁ and b₂, before any
Hochschild cochain is evaluated. No replacement object labels or
single-object basis is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.ColoredBar
open DiagonalWeights

universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z d t : S} {p q m n r : ℤ}

set_option maxHeartbeats 620000

structure Cell (L : Table.{u,v,w} k S) (x y : S) (n : ℤ) where
  exponent : ℤ
  word : Walk L x y
  degree : word.deg = n

def Cell.prepend (a : (Table.hom L y z).X p) (h : p-1+m=n)
    (b : Cell L x y m) : Cell L x z n :=
  ⟨p-1+b.exponent,.cons a b.word,by rw [deg_cons,b.degree,h]⟩

/-- On suspended letters b₁ is minus the original differential. -/
def derivative (a : (Table.hom L y z).X p) (u : Walk L x y) :
    Cell L x z ((Walk.cons a u).deg+1) :=
  ⟨1,.cons ((Table.hom L y z).d p a) u,by simp only [deg_cons]; omega⟩

/-- On a suspended pair b₂ is composition with exponent |a|−1. -/
def product (a : (Table.hom L y z).X p) (b : (Table.hom L d y).X q) (u : Walk L x d) :
    Cell L x z ((Walk.cons a (Walk.cons b u)).deg+1) :=
  ⟨p-1,.cons (L.m rfl a b) u,by simp only [deg_cons]; omega⟩

def headPair (a : (Table.hom L y z).X p) (u : Walk L x y) :
    List (Cell L x z ((Walk.cons a u).deg+1)) :=
  Walk.rec (motive:=fun y u => ∀ a : (Table.hom L y z).X p,
      List (Cell L x z ((Walk.cons a u).deg+1)))
    (fun _ => []) (fun b u _ a => [product a b u]) u a

/-- The list of b₁/b₂ replacements of one actual word. Contributions
from the tail cross the unchanged suspended first arrow. -/
def bCells (u : Walk L x y) : List (Cell L x y (u.deg+1)) :=
  Walk.rec (motive:=fun y u => List (Cell L x y (u.deg+1))) []
    (fun {y z p} a u cs =>
      derivative a u :: (headPair a u ++
        cs.map (Cell.prepend a (by rw [deg_cons]; omega)))) u

theorem bCells_nil (x : S) : bCells (.nil (L:=L) x) = [] := rfl

theorem bCells_cons (a : (Table.hom L y z).X p) (u : Walk L x y) :
    bCells (.cons a u) = derivative a u ::
      (headPair a u ++ (bCells u).map (Cell.prepend a (by rw [deg_cons]; omega))) := rfl

theorem crosses (v : Walk L y z) (a : (Table.hom L d y).X p) (u : Walk L x d) :
    v.append (.cons a u) = (v.append (.cons a (.nil d))).append u := by
  induction v with
  | nil => rfl
  | cons b v ih => simp only [append_cons,ih]

def read (f : TermsAt L r) (v : Walk L y z) (offset : ℤ)
    (b : Cell L x y m) (h : v.deg+m+r=n) : (Table.hom L x z).X n :=
  twist (offset+b.exponent) (f (v.append b.word) (by rw [deg_append,b.degree,h]))

theorem read_prepend (f : TermsAt L r) (v : Walk L y z) (a : (Table.hom L d y).X p)
    (h₀ : p-1+m=q) (b : Cell L x d m) (h : v.deg+q+r=n) :
    read f v (v.deg+r) (Cell.prepend a h₀ b) h =
    read f (v.append (.cons a (.nil d))) ((v.append (.cons a (.nil d))).deg+r) b
      (by rw [deg_append,deg_cons,deg_nil]; omega) := by
  unfold read Cell.prepend
  have e : v.deg+r+(p-1+b.exponent) =
      (v.append (.cons a (.nil d))).deg+r+b.exponent := by
    rw [deg_append,deg_cons,deg_nil]
    omega
  rw [e]
  exact congrArg (twist _) (term_congr f (crosses v a b.word))

theorem read_derivative (f : TermsAt L r) (v : Walk L y z) (a : (Table.hom L d y).X p)
    (u : Walk L x d) (h : v.deg+(p-1+u.deg)+r+1=n) :
    read f v (v.deg+r) (derivative a u) (by rw [deg_cons]; omega) = inside f v a u h := by
  simp only [read,derivative,inside,Slot,twist_succ]

theorem read_product (f : TermsAt L r) (v : Walk L y z) (a : (Table.hom L d y).X p)
    (b : (Table.hom L t d).X q) (u : Walk L x t) (h : v.deg+(p-1+(q-1+u.deg))+r+1=n) :
    read f v (v.deg+r) (product a b u) (by rw [deg_cons,deg_cons]; omega) =
      collapse f v a b u h := rfl

#print axioms bCells_nil
#print axioms bCells_cons
#print axioms crosses
#print axioms read_prepend
#print axioms read_derivative
#print axioms read_product
end HigherReconstruction.PointRecovery.Morita.Table.Walk.ColoredBar
end
