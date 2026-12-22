import HigherReconstruction.DiagonalKellerWalkScanPrefix21

/-! The original raw scan as its exact finite roster of values.
Every processed slot retains both inside and following, in order.
In the prefix scan the last slot sees its genuine unprocessed
suffix, including any seam across the cut. These are raw d values,
not the definition of the independent Keller differential. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower

universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z t : S} {r n : ℤ}

def rawKellerWalkScanFaces21 (f : TermsAt L r) (v : Walk L y z) (u : Walk L x y)
    (h : v.deg+u.deg+r+1=n) : List ((L.hom x z).X n) :=
  Walk.rec (motive:=fun y u => ∀ v : Walk L y z, v.deg+u.deg+r+1=n → List ((L.hom x z).X n))
    (fun _ _ => [])
    (fun a u ih v h =>
      inside f v a u h :: following f v a u h ::
        ih (v.append (Walk.cons a (.nil _)))
          (by rw [deg_append,deg_cons,deg_nil]; rw [deg_cons] at h; omega))
    u v h

theorem rawKellerWalkScanFaces_sum21 (f : TermsAt L r) (u : Walk L x y) :
    ∀ (v : Walk L y z) (h : v.deg+u.deg+r+1=n),
      (rawKellerWalkScanFaces21 f v u h).sum = scan f v u h := by
  induction u with
  | nil =>
    intro v h
    rfl
  | cons a u ih =>
    intro v h
    let v' := v.append (Walk.cons a (.nil _))
    have h' : v'.deg+u.deg+r+1=n := by
      dsimp only [v']
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    change (inside f v a u h :: following f v a u h :: rawKellerWalkScanFaces21 f v' u h').sum =
      scan f v (Walk.cons a u) h
    rw [List.sum_cons,List.sum_cons,ih,scan_cons,add_assoc]

def rawKellerWalkScanPrefixFaces21 (f : TermsAt L r) (v : Walk L z t)
    (w : Walk L y z) (u : Walk L x y) (h : v.deg+w.deg+u.deg+r+1=n) : List ((L.hom x t).X n) :=
  Walk.rec (motive:=fun z w => ∀ v : Walk L z t, v.deg+w.deg+u.deg+r+1=n → List ((L.hom x t).X n))
    (fun _ _ => [])
    (fun a w ih v h =>
      inside f v a (w.append u) (by rw [deg_append]; rw [deg_cons] at h; omega) ::
      following f v a (w.append u) (by rw [deg_append]; rw [deg_cons] at h; omega) ::
      ih (v.append (Walk.cons a (.nil _)))
        (by rw [deg_append,deg_cons,deg_nil]; rw [deg_cons] at h; omega))
    w v h

theorem rawKellerWalkScanPrefixFaces_sum21 (f : TermsAt L r) (w : Walk L y z) (u : Walk L x y) :
    ∀ (v : Walk L z t) (h : v.deg+w.deg+u.deg+r+1=n),
      (rawKellerWalkScanPrefixFaces21 f v w u h).sum = ordinaryWalkScanPrefix21 f v w u h := by
  induction w with
  | nil =>
    intro v h
    rfl
  | cons a w ih =>
    intro v h
    let v' := v.append (Walk.cons a (.nil _))
    have h' : v'.deg+w.deg+u.deg+r+1=n := by
      dsimp only [v']
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    let A : (L.hom x t).X n :=
      inside f v a (w.append u) (by rw [deg_append]; rw [deg_cons] at h; omega)
    let B : (L.hom x t).X n :=
      following f v a (w.append u) (by rw [deg_append]; rw [deg_cons] at h; omega)
    change (A::B::rawKellerWalkScanPrefixFaces21 f v' w u h').sum =
      A+B+ordinaryWalkScanPrefix21 f v' w u h'
    rw [List.sum_cons,List.sum_cons,ih,add_assoc]

#print axioms rawKellerWalkScanFaces_sum21
#print axioms rawKellerWalkScanPrefixFaces_sum21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
