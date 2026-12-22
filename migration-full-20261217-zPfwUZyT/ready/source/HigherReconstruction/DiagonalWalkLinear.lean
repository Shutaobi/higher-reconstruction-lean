import HigherReconstruction.DiagonalWalkRecursion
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


theorem mul_map (A : L.Embedding M) (e : p+q=n) (a : (L.hom y z).X p) (b : (L.hom x y).X q) :
    A.push x z n (L.m e a b) = M.m e (A.push y z p a) (A.push x y q b) := A.arrow.mul _ _ _

theorem deriv_map (A : L.Embedding M) (a : (L.hom y z).X p) :
    A.push y z (p+1) ((L.hom y z).d p a) = (M.hom (A.obj y) (A.obj z)).d p (A.push y z p a) :=
  ((A.arrow.f _ _).comm _ _).symm

theorem mleft (f : TermsAt L r) (v : Walk L y z) (a : (L.hom x y).X p)
    {e : v.deg+r=s} {e' : v.deg+r=t} {w : s+p=n} {w' : t+p=n} :
    L.m w (f v e) a = L.m w' (f v e') a := by
  subst s; subst t; rfl

theorem mright (f : TermsAt L r) (v : Walk L x y) (a : (L.hom y z).X p)
    {e : v.deg+r=s} {e' : v.deg+r=t} {w : p+s=n} {w' : p+t=n} :
    L.m w a (f v e) = L.m w' a (f v e') := by
  subst s; subst t; rfl


variable {f : TermsAt L r} {g : TermsAt M r} (t₀ : Fits A f g)
include t₀

theorem Fits.map_front (u : Walk L x y) (h : u.deg + r + 1 = n) :
    A.push x y n (front f u h) = front g (u.map A) (by rw [deg_map,h]) := by
  cases u with
  | nil => rw [front_nil,map_zero];rfl
  | cons a u =>
    rw [front_cons,twist_map,mul_map,t₀]
    exact congrArg (twist _) (mright _ _ _)

theorem Fits.map_inside (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L x d)
    (h : v.deg + (p-1+u.deg) + r + 1 = n) :
    A.push x z n (inside f v a u h) =
    inside g (v.map A) (A.push d y p a) (u.map A) (by rw [deg_map,deg_map,h]) := by
  rw [inside,inside,map_neg,twist_map,t₀.slot,deriv_map]
  exact congrArg Neg.neg (congrArg₂ twist (by rw [deg_map]) rfl)

theorem Fits.map_collapse (v : Walk L y z) (a : (L.hom d y).X p)
    (b : (L.hom u₀ d).X q) (u : Walk L x u₀)
    (h : v.deg + (p-1+(q-1+u.deg)) + r + 1 = n) :
    A.push x z n (collapse f v a b u h) =
      collapse g (v.map A) (A.push d y p a) (A.push _ _ q b) (u.map A)
        (by rw [deg_map,deg_map,h]) := by
  rw [collapse,collapse,twist_map,t₀.slot,mul_map]
  exact congrArg₂ twist (by rw [deg_map]) rfl

theorem Fits.map_final (v : Walk L y z) (a : (L.hom x y).X p)
    (h : v.deg + (p-1+0) + r + 1 = n) :
    A.push x z n (finalFace f v a h) =
      finalFace g (v.map A) (A.push _ _ p a) (by rw [deg_map,h]) := by
  rw [finalFace,finalFace,map_neg,twist_map,mul_map,t₀]
  apply congrArg Neg.neg
  exact congrArg₂ twist (by rw [deg_map]) (mleft _ _ _)

#print axioms Fits.map_front
#print axioms Fits.map_final
end Walk
end Table
end HigherReconstruction.PointRecovery.Morita
end
