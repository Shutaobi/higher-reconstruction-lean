import HigherReconstruction.DiagonalSignedInsert

/-!
# Literal transport of the signed Walk commutator

Keller, *Derived invariance of higher structures on the Hochschild
complex*, §§2, 4.2–4.6 gives the categorical Hochschild cochain complex,
brace operations, and restriction on actual cochains. This file proves
the raw first-brace/restriction equation for these signed Walk formulas
at arbitrary shifted degrees p,q, prior to any Keller panel or choice
of cohomology model. The resulting cycle equation does not say that the
commutator is closed for all tables, descends modulo boundaries, or
equals an arbitrary panel's abstract bracket.

For the marked route the real inclusions are C.wholeIn (total by
C.whole_total), the two legs of gluing C.smallEquivalence (left_total
and right_total on C.smallArrow), and C.graphSquare W (C.graph_full W).
Their literal endpoint models are small.atCat (solo (ordinaryAlgebra b)),
small.atCat (solo (algebra C.ad)), and the same graph/ambient atCat
objects in DiagonalWalkMatrix/DiagonalWalkPoint. The all-degree
class-of-restriction identity in that model is not a field of FullMap;
FullMap.induces only supplies unshifted degree zero.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} {F : L.Embedding M}
  {p q n : ℤ} {x y z j : S}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200

private theorem endingsMiddleCongr (f : TermsAt L (p+1)) (g : TermsAt L (q+1))
    (v : Walk L j z) (w : Walk L x y) {u u' : Walk L y j}
    {h : v.deg+u.deg+w.deg+(p+q+1)=n} {h' : v.deg+u'.deg+w.deg+(p+q+1)=n}
    (e : u = u') : endings f g v u w h = endings f g v u' w h' := by
  subst u'
  rfl

private theorem beginningsPrefixCongr (f : TermsAt L (p+1)) (g : TermsAt L (q+1))
    (w : Walk L x y) {v v' : Walk L y z}
    {h : v.deg+w.deg+(p+q+1)=n} {h' : v'.deg+w.deg+(p+q+1)=n}
    (e : v = v') : beginnings f g v w h = beginnings f g v' w h' := by
  subst v'
  rfl

variable {f : TermsAt L (p+1)} {g : TermsAt L (q+1)}
  {f' : TermsAt M (p+1)} {g' : TermsAt M (q+1)}
  (Hf : Fits F f f') (Hg : Fits F g g')

include Hf Hg in
theorem Fits.audit_map_endings (v : Walk L j z) (u : Walk L y j) (w : Walk L x y)
    (h : v.deg+u.deg+w.deg+(p+q+1)=n) :
    F.push x z n (endings f g v u w h) =
      endings f' g' (v.map F) (u.map F) (w.map F) (by rw [deg_map,deg_map,deg_map,h]) := by
  induction w with
  | nil => rw [endings_nil,Hf.slot,Hg] <;> rfl
  | cons a w ih =>
    rw [endings_cons,map_add,Hf.slot,Hg,ih]
    exact congrArg (_ + ·) (endingsMiddleCongr f' g' _ _ (map_append F _ _))

include Hf Hg in
theorem Fits.audit_map_beginnings (v : Walk L y z) (w : Walk L x y)
    (h : v.deg+w.deg+(p+q+1)=n) :
    F.push x z n (beginnings f g v w h) =
      beginnings f' g' (v.map F) (w.map F) (by rw [deg_map,deg_map,h]) := by
  induction w with
  | nil => rw [beginnings_nil,Hf.audit_map_endings Hg] <;> rfl
  | cons a w ih =>
    rw [beginnings_cons,map_add,Hf.audit_map_endings Hg,twist_map,ih]
    exact congrArg (_ + ·)
      (congrArg (twist _) (beginningsPrefixCongr f' g' _ (map_append F _ _)))

include Hf Hg in
theorem Fits.audit_map_brace : Fits F (brace f g) (brace f' g') := by
  intro x y n w h
  unfold brace
  rw [Hf.audit_map_beginnings Hg] <;> rfl

include Hf Hg in
theorem Fits.audit_map_commutator :
    Fits F (commutator f g) (commutator f' g') := by
  intro x y n w h
  unfold commutator
  rw [map_sub, (Hf.audit_map_brace Hg) w h, twist_map,
    (Hg.audit_map_brace Hf) (n:=n) w (by omega)]

/-- Even before a class map has been supplied, restricting the signed
commutator is the commutator on the same restricted cochains. -/
theorem audit_pull_commutator (Q : Total F) (f : TermsAt M (p+1)) (g : TermsAt M (q+1))
    (w : Walk L x y) (h : w.deg+(p+q+1)=n) :
    pull Q (commutator f g) w h = commutator (pull Q f) (pull Q g) w h := by
  apply (Q x y n).injective
  rw [(pull_fits Q (commutator f g)) w h,
    ((pull_fits Q f).audit_map_commutator (pull_fits Q g)) w h]

/-- The actual bracket representative, if given by the categorical
cochain construction, restricts to the very same signed bracket words.
There is no assumed HH transfer or input about the target bracket. -/
theorem audit_restrict_cycle_commutator (Q : Total F)
    (c : Walk.Cycle M (p+1)) (d : Walk.Cycle M (q+1)) (e : Walk.Cycle M (p+q+1))
    (he : ∀ {x y : T} {n : ℤ} (w : Walk M x y) (h : w.deg+(p+q+1)=n),
      e.terms w h = commutator c.terms d.terms w h)
    (w : Walk L x y) (h : w.deg+(p+q+1)=n) :
    (Cycle.restrict Q e).terms w h =
      commutator (Cycle.restrict Q c).terms (Cycle.restrict Q d).terms w h := by
  apply (Q x y n).injective
  calc
    _ = e.terms (w.map F) (by rw [deg_map,h]) := (Cycle.restrict_eq Q e) w h
    _ = commutator c.terms d.terms (w.map F) (by rw [deg_map,h]) := he _ _
    _ = _ :=
      (((Cycle.restrict_eq Q c).audit_map_commutator (Cycle.restrict_eq Q d)) w h).symm

#print axioms Fits.audit_map_endings
#print axioms Fits.audit_map_beginnings
#print axioms Fits.audit_map_brace
#print axioms Fits.audit_map_commutator
#print axioms audit_pull_commutator
#print axioms audit_restrict_cycle_commutator
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
