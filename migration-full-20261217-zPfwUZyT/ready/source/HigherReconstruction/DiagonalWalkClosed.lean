import HigherReconstruction.DiagonalWalkLinear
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


variable {f : TermsAt L r} {g : TermsAt M r} (t₀ : Fits A f g)
include t₀

theorem Fits.map_following (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L x d)
    (h : v.deg + (p-1+u.deg) + r + 1 = n) :
    A.push x z n (following f v a u h) =
    following g (v.map A) (A.push d y p a) (u.map A) (by rw [deg_map,deg_map,h]) := by
  cases u with
  | nil => exact t₀.map_final v a h
  | cons b u => exact t₀.map_collapse v a b u h

theorem Fits.map_scan (v : Walk L y z) (u : Walk L x y)
    (h : v.deg + u.deg + r + 1 = n) :
    A.push x z n (scan f v u h) =
    scan g (v.map A) (u.map A) (by rw [deg_map,deg_map,h]) := by
  induction u with
  | nil => rw [scan_nil,map_zero]; rfl
  | cons a u ih =>
    rw [scan_cons,map_add,map_add,t₀.map_inside,t₀.map_following,ih]
    exact congrArg (_ + ·)
      (scan_congr _ _ (map_append _ _ _))

theorem Fits.map_rhs (u : Walk L x y) (h : u.deg+r+1=n) :
    A.push x y n (rhs f u h) = rhs g (u.map A) (by rw [deg_map,h]) := by
  rw [rhs,rhs,map_add,t₀.map_front,t₀.map_scan]; rfl

theorem Fits.closed (q : Total A) (hg : Closed g) : Closed f := by
  intro x y n u h
  apply (q _ _ _).injective
  rw [deriv_map,t₀,t₀.map_rhs,hg]

omit t₀ in
theorem pull_closed (q : Total A) (g : TermsAt M r) (h : Closed g) :
    Closed (pull q g) := Fits.closed (pull_fits q g) q h

#print axioms Fits.map_scan
#print axioms Fits.map_rhs
#print axioms pull_closed
end Walk
end Table
end HigherReconstruction.PointRecovery.Morita
end
