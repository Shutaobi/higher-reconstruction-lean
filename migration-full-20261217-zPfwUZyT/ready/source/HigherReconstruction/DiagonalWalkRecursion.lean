import HigherReconstruction.DiagonalWalkFaces
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


namespace Walk
variable {p q r s n : ℤ} {x y z d u₀ v₀ : S} {A : L.Embedding M}
set_option maxHeartbeats 1100000


variable (f : TermsAt L r)
theorem front_nil (h : 0+r+1=n) : front f (.nil x) h = 0 := rfl

theorem front_cons (a : (L.hom y z).X p) (v : Walk L x y)
    (h : p-1+v.deg+r+1=n) :
    front f (cons a v) h = twist (r*(p-1)) (L.m (by omega) a (f v rfl)) := rfl

theorem following_nil (v : Walk L y z) (a : (L.hom x y).X p)
    (h : v.deg+(p-1+0)+r+1=n) :
    following f v a (.nil x) h = finalFace f v a h := rfl

theorem following_cons (v : Walk L y z) (a : (L.hom d y).X p)
    (b : (L.hom u₀ d).X q) (u : Walk L x u₀)
    (h : v.deg+(p-1+(q-1+u.deg))+r+1=n) :
    following f v a (cons b u) h = collapse f v a b u h := rfl

theorem scan_nil (v : Walk L x z) (h : v.deg+0+r+1=n) :
    scan f v (.nil x) h = 0 := rfl

theorem scan_cons (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L x d)
    (h : v.deg+(p-1+u.deg)+r+1=n) :
    scan f v (cons a u) h = inside f v a u h + following f v a u h +
      scan f (v.append (cons a (.nil d))) u (by rw [deg_append,deg_cons,deg_nil];omega) := rfl

theorem scan_congr {v v' : Walk L y z} (u : Walk L x y)
    {h : v.deg+u.deg+r+1=n} {h' : v'.deg+u.deg+r+1=n} (e : v = v') :
    scan f v u h = scan f v' u h' := by subst v';rfl

theorem slot_congr (v : Walk L y z) (u : Walk L x d)
    {h : v.deg + (p-1 + u.deg) + r = n}
    {a b : (L.hom d y).X p} (e : a = b) :
    Slot f v u h a = Slot f v u h b := by subst b;rfl

#print axioms scan_cons
end Walk
end Table
end HigherReconstruction.PointRecovery.Morita
end
