import HigherReconstruction.DiagonalWalkProfileTensor
import HigherReconstruction.DiagonalWalkProfileInverse
import HigherReconstruction.DiagonalWalkColoredBarCells

/-! # Each actual b₁/b₂ cell is read by its own homogeneous tensor profile

This is a pure-input compatibility, before grouping the differential
into a linearly extending graded product of all profile factors. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.DegreeProfile
open DiagonalWeights

universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z : S} {n m r : ℤ}

set_option maxHeartbeats 620000

theorem weight_of_word (u : Walk L x y) : weight (reify u).shape = u.deg := by
  have e : (reify u).word.deg = weight (reify u).shape :=
    eval_weight L (reify u).shape (reify u).values
  rw [word_reify] at e
  exact e.symm

private theorem transport_word (f : TermsAt L r) (v u : Walk L x y) (e : v = u)
    (hv : v.deg+r=m) (hu : u.deg+r=n) (h : m=n) :
    cast (congrArg (Table.hom L x y).X h) (f v hv) = f u hu := by
  cases h
  exact term_congr f e

def tensorOnWord (f : TermsAt L r) (hf : Multilinear f) (u : Walk L x y)
    (h : u.deg+r=n) : (Table.hom L x y).X n :=
  cast (congrArg (Table.hom L x y).X ((congrArg (·+r) (weight_of_word u)).trans h))
    (tensorCoefficient f hf (reify u).shape (PiTensorProduct.tprod k (reify u).values))

theorem tensorOnWord_read (f : TermsAt L r) (hf : Multilinear f) (u : Walk L x y)
    (h : u.deg+r=n) : tensorOnWord f hf u h = f u h := by
  unfold tensorOnWord
  rw [tensorCoefficient_tprod]
  unfold coefficient
  exact transport_word f (reify u).word u (word_reify u) _ _
    ((congrArg (·+r) (weight_of_word u)).trans h)

def tensorOnCell (f : TermsAt L r) (hf : Multilinear f) (v : Walk L y z) (offset : ℤ)
    (C : ColoredBar.Cell L x y m) (h : v.deg+m+r=n) : (Table.hom L x z).X n :=
  twist (offset+C.exponent)
    (tensorOnWord f hf (v.append C.word) (by rw [deg_append,C.degree,h]))

/-- An independently inserted actual signed b₁ or b₂ cell is evaluated
with its own reified output profile, exactly at the original word. -/
theorem tensorOnCell_read (f : TermsAt L r) (hf : Multilinear f) (v : Walk L y z) (offset : ℤ)
    (C : ColoredBar.Cell L x y m) (h : v.deg+m+r=n) :
    tensorOnCell f hf v offset C h = ColoredBar.read f v offset C h := by
  unfold tensorOnCell ColoredBar.read
  rw [tensorOnWord_read]

theorem tensorInputBar_read (f : TermsAt L r) (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L x y) (h : v.deg+(u.deg+1)+r=n) :
    ((ColoredBar.bCells u).map (fun C =>
      tensorOnCell f hf v (v.deg+r) C h)).sum =
    ((ColoredBar.bCells u).map (fun C =>
      ColoredBar.read f v (v.deg+r) C h)).sum := by
  simp only [tensorOnCell_read]

#print axioms tensorOnWord_read
#print axioms tensorOnCell_read
#print axioms tensorInputBar_read
end HigherReconstruction.PointRecovery.Morita.Table.Walk.DegreeProfile
end
