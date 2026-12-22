import HigherReconstruction.DiagonalSignedInsert

/-! # Literal low-degree bracket with strict scalar cocycles
The first result is on all categorical words, not an equality in an
abstract Hochschild model. Its strict family can in particular be either
ambient `Chart.axis`. The degree-one result computes only the empty-word
coefficient, without assuming an ambient representative is unary.
-/
noncomputable section

namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights (twist)

universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {q n : ℤ} {x y z d : S}

set_option maxHeartbeats 550000
set_option maxRecDepth 5000

private theorem ambient_twist_zero {G : Type*} [AddCommGroup G] (m : ℤ) :
    twist m (0 : G) = 0 := by
  unfold twist
  split
  · rfl
  · exact neg_zero

/-- The strict zero-ary cocycle in shifted degree minus one. -/
abbrev strictTerms (s : L.Strict) : TermsAt L ((-1 : ℤ)+1) :=
  constant s

theorem endings_strict_outer (s : L.Strict) (g : TermsAt L (q+1))
    (v : Walk L d z) (u : Walk L y d) (w : Walk L x y)
    (h : v.deg+u.deg+w.deg+((-1 : ℤ)+q+1)=n) :
    endings (p:=-1) (strictTerms s) g v u w h = 0 := by
  induction w with
  | nil => rw [endings_nil,constant_slot]
  | cons a w ih => rw [endings_cons,constant_slot,ih,add_zero]

theorem beginnings_strict_outer (s : L.Strict) (g : TermsAt L (q+1))
    (v : Walk L y z) (w : Walk L x y) (h : v.deg+w.deg+((-1 : ℤ)+q+1)=n) :
    beginnings (p:=-1) (strictTerms s) g v w h = 0 := by
  induction w with
  | nil => rw [beginnings_nil,endings_strict_outer]
  | cons a w ih => rw [beginnings_cons,endings_strict_outer,ih,ambient_twist_zero,add_zero]

/-- A zero-ary outer cochain is zero on any inserted argument. -/
theorem brace_strict_outer (s : L.Strict) (g : TermsAt L (q+1))
    (w : Walk L x y) (h : w.deg+((-1 : ℤ)+q+1)=n) :
    brace (p:=-1) (strictTerms s) g w h = 0 := by
  unfold brace
  exact beginnings_strict_outer s g (.nil _) w _

/-- The literal full-table commutator of the two strict scalar
representatives is zero, including on mixed and empty words. -/
theorem commutator_strict_pair (s t : L.Strict) (w : Walk L x y)
    (h : w.deg+((-1 : ℤ)+(-1)+1)=n) :
    commutator (p:=-1) (q:=-1) (strictTerms s) (strictTerms t) w h = 0 := by
  unfold commutator
  simp only [brace_strict_outer,ambient_twist_zero,sub_zero]

/-- The exact head of [f,s], for a cochain f in shifted degree zero
and a strict scalar s, is the unary part of f on the actual scalar.
No restriction inverse or assumption about higher arities is used. -/
theorem commutator_strict_empty (f : TermsAt L ((0 : ℤ)+1)) (s : L.Strict) (x : S) :
    commutator (p:=0) (q:=-1) f (strictTerms s) (.nil x) (n:=0) rfl =
      f (.cons (s.z x).val (.nil x)) (n:=0) rfl := by
  unfold commutator
  rw [brace_strict_outer,ambient_twist_zero,sub_zero]
  unfold brace
  (rw [beginnings_nil,endings_nil]; rfl)

#print axioms endings_strict_outer
#print axioms beginnings_strict_outer
#print axioms brace_strict_outer
#print axioms commutator_strict_pair
#print axioms commutator_strict_empty
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
