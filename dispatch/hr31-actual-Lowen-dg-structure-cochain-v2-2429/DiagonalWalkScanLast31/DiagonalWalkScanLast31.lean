import HigherReconstruction.DiagonalWalkRecursion

/-! Isolate the genuine final-output multiplication in the native
prefix scan. No replacement words or changed suspension conventions. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d t : S} {r p q n : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 130000

def lastStep31 (f : TermsAt L r) (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L x d) :
    v.deg+(p-1+u.deg)+r+1=n → (L.hom x z).X n :=
  Walk.rec (motive:=fun d u => (L.hom d y).X p →
    v.deg+(p-1+u.deg)+r+1=n → (L.hom x z).X n)
    (fun a h => finalFace f v a h)
    (fun _ _ _ _ _ => 0) u a

def scanLast31 (f : TermsAt L r) (v : Walk L y z) (u : Walk L x y) :
    v.deg+u.deg+r+1=n → (L.hom x z).X n :=
  Walk.rec (motive:=fun y u => ∀ v : Walk L y z,
    v.deg+u.deg+r+1=n → (L.hom x z).X n)
    (fun _ _ => 0)
    (fun a u ih v h => lastStep31 f v a u h + ih (v.append (.cons a (.nil _))) (by
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega)) u v

theorem lastStep31_nil (f : TermsAt L r) (v : Walk L y z) (a : (L.hom x y).X p)
    (h : v.deg+(p-1+0)+r+1=n) :
    lastStep31 f v a (.nil x) h = finalFace f v a h := rfl

theorem lastStep31_cons (f : TermsAt L r) (v : Walk L y z) (a : (L.hom d y).X p)
    (b : (L.hom t d).X q) (u : Walk L x t)
    (h : v.deg+(p-1+(q-1+u.deg))+r+1=n) :
    lastStep31 f v a (.cons b u) h = 0 := rfl

theorem scanLast31_nil (f : TermsAt L r) (v : Walk L x z) (h : v.deg+0+r+1=n) :
    scanLast31 f v (.nil x) h = 0 := rfl

theorem scanLast31_cons (f : TermsAt L r) (v : Walk L y z) (a : (L.hom d y).X p)
    (u : Walk L x d) (h : v.deg+(p-1+u.deg)+r+1=n) :
    scanLast31 f v (.cons a u) h = lastStep31 f v a u h +
      scanLast31 f (v.append (.cons a (.nil d))) u (by rw [deg_append,deg_cons,deg_nil];omega) := rfl

#print axioms lastStep31_nil
#print axioms lastStep31_cons
#print axioms scanLast31_nil
#print axioms scanLast31_cons
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
