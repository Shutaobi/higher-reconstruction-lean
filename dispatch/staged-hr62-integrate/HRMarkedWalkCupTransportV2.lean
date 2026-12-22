import HigherReconstruction.HRMarkedWalkUnitTransport

/-!
# The literal cup on signed Walk cochains, before any HH model

Use ordinary degrees r,s, so the product has ordinary degree r+s
(shifted p+q+1 if r=p+1, s=q+1). At each cut v|w the sign is
(-1)^(s * v.deg). In the suspended Taylor convention of OddRoofBrace
the outer factor (-1)^p and the binary face sign (-1)^(v.deg+p)
combine with the second insertion sign (-1)^(q*v.deg) to give that
same cut sign. Both empty end cuts are retained.

This file restricts that actual pointwise formula and proves its
empty-cochain unit identities. The restriction proof applies to
whole_total, both total legs of C.smallArrow, and graph_full W.
There is no P₀ assumption and no claim here that arbitrary two
cochains give a descended cohomology product.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
open DiagonalEnriched (twist_zero)
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T} {F : L.Embedding M}
  {r s n j : ℤ} {x y z d : S}
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200

def auditCupPiece (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) (h : v.deg+w.deg+(r+s)=n) :
    (L.hom x z).X n :=
  twist (s*v.deg) (L.m (show (v.deg+r)+(w.deg+s)=n by omega) (f v rfl) (g w rfl))

def auditCupScan (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) :
    v.deg+w.deg+(r+s)=n → (L.hom x z).X n :=
  Walk.rec (motive:=fun y w => ∀ v : Walk L y z, v.deg+w.deg+(r+s)=n → (L.hom x z).X n)
    (fun v h => auditCupPiece f g v (.nil _) h)
    (fun a t ih v h => auditCupPiece f g v (.cons a t) h +
      ih (v.append (.cons a (.nil _))) (by
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega))
    w v

private theorem auditCupScan_nil (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L x z) (h : v.deg+0+(r+s)=n) :
    auditCupScan f g v (.nil x) h = auditCupPiece f g v (.nil x) h := rfl

private theorem auditCupScan_cons (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom d y).X j) (w : Walk L x d)
    (h : v.deg+(j-1+w.deg)+(r+s)=n) :
    auditCupScan f g v (.cons a w) h = auditCupPiece f g v (.cons a w) h +
      auditCupScan f g (v.append (.cons a (.nil _))) w
        (by rw [deg_append,deg_cons,deg_nil]; omega) := rfl

def auditWalkCup (f : TermsAt L r) (g : TermsAt L s) : TermsAt L (r+s) :=
  fun w e => auditCupScan f g (.nil _) w (by rw [deg_nil,zero_add]; exact e)

private theorem cupMulCongr (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y)
    {a a' b b' : ℤ} {e : v.deg+r=a} {e' : v.deg+r=a'}
    {d : w.deg+s=b} {d' : w.deg+s=b'} {h : a+b=n} {h' : a'+b'=n} :
    L.m h (f v e) (g w d) = L.m h' (f v e') (g w d') := by
  subst a
  subst a'
  subst b
  subst b'
  rfl

private theorem cupScanPrefixCongr (f : TermsAt L r) (g : TermsAt L s)
    (w : Walk L x y) {v v' : Walk L y z}
    {h : v.deg+w.deg+(r+s)=n} {h' : v'.deg+w.deg+(r+s)=n}
    (e : v=v') : auditCupScan f g v w h = auditCupScan f g v' w h' := by
  subst v'
  rfl

variable {f : TermsAt L r} {g : TermsAt L s} {f' : TermsAt M r} {g' : TermsAt M s}
    (Hf : Fits F f f') (Hg : Fits F g g')

include Hf Hg in
theorem Fits.audit_map_cup_piece (v : Walk L y z) (w : Walk L x y)
    (h : v.deg+w.deg+(r+s)=n) :
    F.push x z n (auditCupPiece f g v w h) =
      auditCupPiece f' g' (v.map F) (w.map F) (by rw [deg_map,deg_map,h]) := by
  rw [auditCupPiece,auditCupPiece,twist_map,mul_map,Hf,Hg]
  exact congrArg₂ twist (by rw [deg_map]) (cupMulCongr f' g' _ _)

include Hf Hg in
theorem Fits.audit_map_cup_scan (v : Walk L y z) (w : Walk L x y)
    (h : v.deg+w.deg+(r+s)=n) :
    F.push x z n (auditCupScan f g v w h) =
      auditCupScan f' g' (v.map F) (w.map F) (by rw [deg_map,deg_map,h]) := by
  induction w with
  | nil => rw [auditCupScan_nil,Fits.audit_map_cup_piece Hf Hg]; rfl
  | cons a w ih =>
    rw [auditCupScan_cons,map_add,Fits.audit_map_cup_piece Hf Hg,ih]
    exact congrArg (_ + ·) (cupScanPrefixCongr f' g' _ (map_append F _ _))

include Hf Hg in
theorem Fits.audit_map_walk_cup :
    Fits F (auditWalkCup f g) (auditWalkCup f' g') := by
  intro x y n w h
  unfold auditWalkCup
  rw [Fits.audit_map_cup_scan Hf Hg]; rfl

theorem audit_pull_walk_cup (Q : Total F) (f : TermsAt M r) (g : TermsAt M s)
    (w : Walk L x y) (h : w.deg+(r+s)=n) :
    pull Q (auditWalkCup f g) w h = auditWalkCup (pull Q f) (pull Q g) w h := by
  apply (Q x y n).injective
  rw [(pull_fits Q (auditWalkCup f g)) w h,
    (Fits.audit_map_walk_cup (pull_fits Q f) (pull_fits Q g)) w h]

private theorem cupScan_const_left_nonempty (a : L.Strict) (g : TermsAt L s)
    (u : (L.hom d z).X j) (v : Walk L y d) (w : Walk L x y)
    (h : (cons u v).deg+w.deg+(0+s)=n) :
    auditCupScan (constant a) g (cons u v) w h = 0 := by
  induction w with
  | nil =>
    rw [auditCupScan_nil,auditCupPiece,constant_cons,map_zero,LinearMap.zero_apply,twist_zero]
  | cons b w ih =>
    rw [auditCupScan_cons,auditCupPiece,constant_cons,map_zero,LinearMap.zero_apply,twist_zero,
      zero_add]
    exact ih (v.append (cons b (.nil _))) _

private theorem cupPiece_const_left_empty (a : L.Strict) (g : TermsAt L s)
    (w : Walk L x y) (h : w.deg+s=n) :
    auditCupPiece (constant a) g (.nil y) w (by simpa only [deg_nil,zero_add] using h) =
      L.m (zero_add n) (a.z y).val (g w h) := by
  subst n
  change twist (s*0) (L.m (zero_add (w.deg+s)) (head (constant a) y) (g w rfl)) = _
  simp only [mul_zero,twist,Int.zero_emod,if_true,constant_head]

/-- Only the actual empty first cut survives when the first factor is
a strict degree-zero constant family. -/
theorem audit_walk_cup_const_left (a : L.Strict) (g : TermsAt L s)
    (w : Walk L x y) (h : w.deg+s=n) :
    auditWalkCup (constant a) g w (by rw [zero_add]; exact h) =
      L.m (zero_add n) (a.z y).val (g w h) := by
  cases w with
  | nil =>
    rw [auditWalkCup,auditCupScan_nil]
    exact cupPiece_const_left_empty a g (.nil _) h
  | cons b w =>
    have hs : (cons b (.nil _)).deg+w.deg+(0+s)=n := by
      rw [deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    have tail := cupScan_const_left_nonempty a g b (.nil _) w hs
    rw [auditWalkCup,auditCupScan_cons]
    change auditCupPiece (constant a) g (.nil _) (.cons b w)
      (by simpa only [deg_nil,zero_add] using h) +
      auditCupScan (constant a) g (.cons b (.nil _)) w hs = _
    rw [tail,add_zero]
    exact cupPiece_const_left_empty a g (.cons b w) h

private theorem cupAppendNil (v : Walk L x y) : v.append (.nil x) = v := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [append_cons,ih]

private theorem cupAppendAssoc (v : Walk L y z) (u : Walk L d y) (w : Walk L x d) :
    (v.append u).append w = v.append (u.append w) := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [append_cons,append_cons,append_cons,ih]

private theorem cupScan_const_right (f : TermsAt L r) (a : L.Strict)
    (v : Walk L y z) (w : Walk L x y) (h : v.deg+w.deg+(r+0)=n) :
    auditCupScan f (constant a) v w h =
      L.m (add_zero n) (f (v.append w) (by rw [deg_append]; omega)) (a.z x).val := by
  induction w with
  | nil =>
    have e : v.deg+r=n := by simpa only [deg_nil,add_zero] using h
    cases e
    rw [auditCupScan_nil,auditCupPiece]
    simp only [zero_mul,twist,Int.zero_emod,if_true]
    have hf : f (v.append (.nil x)) (by rw [deg_append,deg_nil,add_zero]) = f v rfl :=
      term_congr f (cupAppendNil v)
    change L.m (add_zero (v.deg+r)) (f v rfl) (head (constant a) x) =
      L.m (add_zero (v.deg+r)) (f (v.append (.nil x))
        (by rw [deg_append,deg_nil,add_zero])) (a.z x).val
    rw [constant_head,hf]
  | cons b w ih =>
    rw [auditCupScan_cons,auditCupPiece,constant_cons,map_zero,twist_zero,zero_add,ih]
    exact congrArg (fun t => L.m (add_zero _) t (a.z x).val)
      (term_congr f (show (v.append (.cons b (.nil _))).append w = v.append (.cons b w) from
        cupAppendAssoc v (.cons b (.nil _)) w))

/-- Only the actual empty last cut survives for a strict degree-zero
right factor. The remaining real product is on the original output. -/
theorem audit_walk_cup_const_right (f : TermsAt L r) (a : L.Strict)
    (w : Walk L x y) (h : w.deg+r=n) :
    auditWalkCup f (constant a) w (by rw [add_zero]; exact h) =
      L.m (add_zero n) (f w h) (a.z x).val := by
  unfold auditWalkCup
  rw [cupScan_const_right]; rfl

theorem audit_walk_cup_unit_left (g : TermsAt L s)
    (w : Walk L x y) (h : w.deg+s=n) :
    auditWalkCup (auditUnitCycle L).terms g w (by rw [zero_add]; exact h) = g w h :=
  (audit_walk_cup_const_left (auditUnitFamily L) g w h).trans (L.unit (g w h)).1

theorem audit_walk_cup_unit_right (f : TermsAt L r)
    (w : Walk L x y) (h : w.deg+r=n) :
    auditWalkCup f (auditUnitCycle L).terms w (by rw [add_zero]; exact h) = f w h :=
  (audit_walk_cup_const_right f (auditUnitFamily L) w h).trans (L.unit (f w h)).2

#print axioms Fits.audit_map_cup_piece
#print axioms Fits.audit_map_cup_scan
#print axioms Fits.audit_map_walk_cup
#print axioms audit_pull_walk_cup
#print axioms audit_walk_cup_const_left
#print axioms audit_walk_cup_const_right
#print axioms audit_walk_cup_unit_left
#print axioms audit_walk_cup_unit_right
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
