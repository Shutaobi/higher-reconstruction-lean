import HigherReconstruction.DiagonalSignedInsert

/-! # Literal restriction at a fixed first-brace insertion position
The sum is the already existing multi-object signed `Walk.endings`,
with its empty middle blocks. No choice of a Hochschild class model
or invertibility of restriction occurs here.
-/
noncomputable section

namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w a
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T} {A : L.Embedding M}
  {p q r r' n : ℤ} {x y z d : S}

set_option maxHeartbeats 720000
set_option maxRecDepth 5000

/-- The inner result has the same dependent degree whichever degree
proof is used to read it. This is needed after transport of a word. -/
private theorem slot_result_degree (f : TermsAt L (p+1)) (g : TermsAt L (q+1))
    (v : Walk L d z) (u : Walk L y d) (w : Walk L x y)
    {h : u.deg+(q+1)=r} {h' : u.deg+(q+1)=r'}
    {e : v.deg+(r-1+w.deg)+(p+1)=n} {e' : v.deg+(r'-1+w.deg)+(p+1)=n} :
    Slot f v w e (g u h) = Slot f v w e' (g u h') := by
  subst r
  subst r'
  rfl

private theorem endings_congr_center (f : TermsAt L (p+1)) (g : TermsAt L (q+1))
    (v : Walk L d z) (w : Walk L x y) {u u' : Walk L y d}
    {e : v.deg+u.deg+w.deg+(p+q+1)=n} {e' : v.deg+u'.deg+w.deg+(p+q+1)=n}
    (h : u = u') : endings f g v u w e = endings f g v u' w e' := by
  subst u'
  rfl

variable {f : TermsAt L (p+1)} {g : TermsAt L (q+1)}
  {f' : TermsAt M (p+1)} {g' : TermsAt M (q+1)}
  (j : Fits A f f') (l : Fits A g g')

/- One nested slot, with its actual inner and outer letters, commutes
with the full-subcategory reads. Its inner-degree index stays fixed. -/
include j l in
theorem Fits.map_nested_slot (v : Walk L d z) (u : Walk L y d) (w : Walk L x y)
    (h : u.deg+(q+1)=r) (e : v.deg+(r-1+w.deg)+(p+1)=n) :
    A.push x z n (Slot f v w e (g u h)) =
      Slot f' (v.map A) (w.map A) (by rw [deg_map,deg_map,e])
        (g' (u.map A) (by rw [deg_map,h])) := by
  rw [j.slot, l u h]

/- Sum over every possible ending at the chosen insertion position.
Both sides are the literal multi-object formula, not just its image
in a one-object or coderivation model. -/
include j l in
theorem Fits.map_endings (v : Walk L d z) (u : Walk L y d) (w : Walk L x y)
    (e : v.deg+u.deg+w.deg+(p+q+1)=n) :
    A.push x z n (endings f g v u w e) =
      endings f' g' (v.map A) (u.map A) (w.map A) (by rw [deg_map,deg_map,deg_map,e]) := by
  induction w with
  | nil =>
    have h' : (v.map A).deg+(u.map A).deg+0+(p+q+1)=n := by
      simpa only [deg_map,deg_nil] using e
    change A.push x z n (endings f g v u (.nil x) e) =
      endings f' g' (v.map A) (u.map A) (.nil (A.obj x)) h'
    rw [endings_nil,endings_nil,j.map_nested_slot l]
    exact slot_result_degree f' g' _ _ _
  | @cons y₀ y₁ r₀ a w ih =>
    have h' : (v.map A).deg+(u.map A).deg+(r₀-1+(w.map A).deg)+(p+q+1)=n := by
      simpa only [deg_map,deg_cons] using e
    change A.push x z n (endings f g v u (.cons a w) e) =
      endings f' g' (v.map A) (u.map A) (.cons (A.push y₀ y₁ r₀ a) (w.map A)) h'
    rw [endings_cons,endings_cons,map_add,j.map_nested_slot l,ih]
    refine congrArg₂ ((· + ·)) (slot_result_degree f' g' _ _ _) ?_
    exact endings_congr_center f' g' _ _ (by simp only [map_append,map_cons,map_nil])

#print axioms Fits.map_nested_slot
#print axioms Fits.map_endings
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
