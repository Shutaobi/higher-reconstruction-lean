import HigherReconstruction.DiagonalWalkRecursion

/-! Split the original signed scan at a literal concatenation.
The prefix recursion reads the native inside/following terms on the
whole remaining suffix, so its last slot still sees the true neighbor
across the cut. No free linear basis of pure walks is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower

universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z t s : S} {p r n : ℤ}

private theorem append_right_nil_scan21 (v : Walk L y z) : v.append (.nil y) = v := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [append_cons,ih]

private theorem append_assoc_scan21 (v : Walk L y z) (w : Walk L x y) (u : Walk L s x) :
    (v.append w).append u = v.append (w.append u) := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [append_cons,ih]

private theorem scan_rest_congr21 (f : TermsAt L r) (v : Walk L y z)
    {u u' : Walk L x y} (e : u=u') (h : v.deg+u.deg+r+1=n)
    (h' : v.deg+u'.deg+r+1=n) : scan f v u h = scan f v u' h' := by
  cases e
  rfl

def ordinaryWalkScanPrefix21 (f : TermsAt L r) (v : Walk L z t)
    (w : Walk L y z) (u : Walk L x y) (h : v.deg+w.deg+u.deg+r+1=n) :
    (L.hom x t).X n :=
  Walk.rec (motive:=fun z w =>
    ∀ v : Walk L z t, v.deg+w.deg+u.deg+r+1=n → (L.hom x t).X n)
    (fun _ _ => 0)
    (fun a w ih v h =>
      inside f v a (w.append u) (by rw [deg_append]; rw [deg_cons] at h; omega) +
      following f v a (w.append u) (by rw [deg_append]; rw [deg_cons] at h; omega) +
      ih (v.append (cons a (.nil _))) (by
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega))
    w v h

private theorem scanPrefix_nil21 (f : TermsAt L r) (v : Walk L y t)
    (u : Walk L x y) (h : v.deg+0+u.deg+r+1=n) :
    ordinaryWalkScanPrefix21 f v (.nil y) u h = 0 := rfl

private theorem scanPrefix_cons21 (f : TermsAt L r) (v : Walk L z t)
    (a : (L.hom s z).X p) (w : Walk L y s) (u : Walk L x y)
    (h : v.deg+(p-1+w.deg)+u.deg+r+1=n) :
    ordinaryWalkScanPrefix21 f v (cons a w) u h =
      inside f v a (w.append u) (by rw [deg_append]; omega) +
      following f v a (w.append u) (by rw [deg_append]; omega) +
      ordinaryWalkScanPrefix21 f (v.append (cons a (.nil s))) w u
        (by rw [deg_append,deg_cons,deg_nil]; omega) := rfl

theorem ordinaryWalk_scan_append_split21 (f : TermsAt L r) (v : Walk L z t)
    (w : Walk L y z) (u : Walk L x y) (h : v.deg+w.deg+u.deg+r+1=n) :
    scan f v (w.append u) (by rw [deg_append]; omega) =
      ordinaryWalkScanPrefix21 f v w u h +
      scan f (v.append w) u (by rwa [deg_append]) := by
  induction w with
  | nil =>
    rw [scanPrefix_nil21,zero_add]
    exact scan_congr (n:=n) f u
      (h:=by rwa [deg_nil,add_zero] at h)
      (h':=by rwa [deg_append])
      (append_right_nil_scan21 v).symm
  | cons a w ih =>
    let v' := v.append (cons a (.nil _))
    have h' : v'.deg+w.deg+u.deg+r+1=n := by
      dsimp only [v']
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    have hv : v'.append w = v.append (cons a w) := by
      dsimp only [v']
      rw [append_assoc_scan21,append_cons,append_nil]
    have hr : (v'.append w).deg+u.deg+r+1=n := by rwa [deg_append]
    have hs : (v.append (cons a w)).deg+u.deg+r+1=n := by rwa [deg_append]
    calc
      _ = scan f v (cons a (w.append u)) (by
          rw [deg_cons,deg_append]; rw [deg_cons] at h; omega) :=
        scan_rest_congr21 f v (append_cons a w u)
          (by rw [deg_append]; omega)
          (by rw [deg_cons,deg_append]; rw [deg_cons] at h; omega)
      _ = _ := by
        rw [scan_cons,scanPrefix_cons21,ih v' h',scan_congr f u (h:=hr) (h':=hs) hv]
        simp only [add_assoc]
        rfl

#print axioms ordinaryWalkScanPrefix21
#print axioms ordinaryWalk_scan_append_split21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
