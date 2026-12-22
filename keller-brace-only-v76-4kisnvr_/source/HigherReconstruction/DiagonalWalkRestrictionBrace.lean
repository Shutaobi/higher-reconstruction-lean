import HigherReconstruction.DiagonalWalkRestrictionEndings

/-! # Actual first brace under literal categorical restriction
The signed sum and commutator are exactly the multi-object operations
in DiagonalSignedInsert. No interpretation of the ambient abstract
Gerstenhaber groups, closedness theorem, or Keller bijectivity is used.
-/
noncomputable section

namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights (twist twist_map)
universe u v w a
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T} {A : L.Embedding M}
  {p q n : ℤ} {x y z : S}

set_option maxHeartbeats 780000
set_option maxRecDepth 5400

private theorem beginnings_congr_prefix (f : TermsAt L (p+1)) (g : TermsAt L (q+1))
    (w : Walk L x y) {v v' : Walk L y z}
    {e : v.deg+w.deg+(p+q+1)=n} {e' : v'.deg+w.deg+(p+q+1)=n}
    (h : v = v') : beginnings f g v w e = beginnings f g v' w e' := by
  subst v'
  rfl

variable {f : TermsAt L (p+1)} {g : TermsAt L (q+1)}
  {f' : TermsAt M (p+1)} {g' : TermsAt M (q+1)}
  (j : Fits A f f') (l : Fits A g g')

/- The sign q(r−1) for the crossed arrow is literally the same on
both sides: the hom push is in the same homogeneous degree r. -/
include j l in
theorem Fits.map_beginnings (v : Walk L y z) (w : Walk L x y)
    (e : v.deg+w.deg+(p+q+1)=n) :
    A.push x z n (beginnings f g v w e) =
      beginnings f' g' (v.map A) (w.map A) (by rw [deg_map,deg_map,e]) := by
  induction w with
  | nil =>
    have h' : (v.map A).deg+0+(p+q+1)=n := by
      simpa only [deg_map,deg_nil] using e
    change A.push x z n (beginnings f g v (.nil x) e) =
      beginnings f' g' (v.map A) (.nil (A.obj x)) h'
    rw [beginnings_nil,beginnings_nil]
    exact j.map_endings l v (.nil _) (.nil _) (by simpa only [deg_nil,add_zero] using e)
  | @cons y₀ y₁ r₀ a w ih =>
    have h' : (v.map A).deg+(r₀-1+(w.map A).deg)+(p+q+1)=n := by
      simpa only [deg_map,deg_cons] using e
    change A.push x z n (beginnings f g v (.cons a w) e) =
      beginnings f' g' (v.map A) (.cons (A.push y₀ y₁ r₀ a) (w.map A)) h'
    rw [beginnings_cons,beginnings_cons,map_add,twist_map]
    refine congrArg₂ (· + ·) ?_ (congrArg (twist _) ?_)
    · exact j.map_endings l v (.nil _) (.cons a w) (by simpa only [deg_nil,add_zero] using e)
    · rw [ih]
      exact beginnings_congr_prefix f' g' _ (by simp only [map_append,map_cons,map_nil])

include j l in
theorem Fits.map_brace : Fits A (brace f g) (brace f' g') := by
  intro x y n w h
  unfold brace
  simpa only [map_nil] using
    (j.map_beginnings l (.nil y) w (by rw [deg_nil,zero_add]; exact h))

include j l in
theorem Fits.map_commutator : Fits A (commutator f g) (commutator f' g') := by
  intro x y n w h
  unfold commutator
  rw [map_sub,twist_map,j.map_brace l w h,
    l.map_brace j w (by omega : w.deg+(q+p+1)=n)]

/-- If an actual ambient cycle represents the commutator, its literal
restriction is the commutator of the two restricted cycles.  Existence
of such an ambient cycle is not supplied by this statement. -/
theorem Cycle.restrict_commutator_terms (t : Total A)
    (c : Cycle M (p+1)) (d : Cycle M (q+1)) (e : Cycle M (p+q+1))
    (he : ∀ {x' y' : T} {n' : ℤ} (w : Walk M x' y') (h : w.deg+(p+q+1)=n'),
      e.terms w h = commutator c.terms d.terms w h)
    (w : Walk L x y) (h : w.deg+(p+q+1)=n) :
    (Cycle.restrict t e).terms w h =
      commutator (Cycle.restrict t c).terms (Cycle.restrict t d).terms w h := by
  apply (t x y n).injective
  exact (Cycle.restrict_eq t e w h).trans
    ((he (w.map A) (by rw [deg_map,h])).trans
      ((Fits.map_commutator (Cycle.restrict_eq t c) (Cycle.restrict_eq t d)) w h).symm)

#print axioms Fits.map_beginnings
#print axioms Fits.map_brace
#print axioms Fits.map_commutator
#print axioms Cycle.restrict_commutator_terms
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
