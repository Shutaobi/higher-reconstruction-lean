import HigherReconstruction.DiagonalWalkCycle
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



variable (f : TermsAt L (p+1)) (g : TermsAt L (q+1))

/-- First brace on composable arrows: fix the insertion position and
sum over all endings, including the empty middle block. The left
prefix is v, the portion already assigned to g is u, w is unscanned. -/
def endings (v : Walk L d z) (u : Walk L y d) (w : Walk L x y) :
    v.deg+u.deg+w.deg+(p+q+1)=n → (L.hom x z).X n :=
  Walk.rec (motive:=fun y w => ∀ u : Walk L y d,
      v.deg+u.deg+w.deg+(p+q+1)=n → (L.hom x z).X n)
    (fun u h => Slot f v (.nil _) (by omega) (g u rfl))
    (fun a t ih u h =>
      Slot f v (.cons a t) (by omega) (g u rfl) +
      ih (u.append (.cons a (.nil _))) (by
        rw [deg_append,deg_cons,deg_nil];rw [deg_cons] at h;omega))
    w u

theorem endings_nil (v : Walk L d z) (u : Walk L x d)
    (h : v.deg+u.deg+0+(p+q+1)=n) :
    endings f g v u (.nil x) h = Slot f v (.nil _) (by rw [deg_nil];omega) (g u rfl) := rfl

theorem endings_cons (v : Walk L d z) (u : Walk L y d)
    (a : (L.hom u₀ y).X r) (w : Walk L x u₀) (h : v.deg+u.deg+(r-1+w.deg)+(p+q+1)=n) :
    endings f g v u (.cons a w) h =
    Slot f v (.cons a w) (by rw [deg_cons];omega) (g u rfl) +
      endings f g v (u.append (.cons a (.nil _))) w (by
        rw [deg_append,deg_cons,deg_nil];omega) := rfl

/-- Sum over all possible starting positions. Crossing a homogeneous
arrow of degree r contributes the sign (−1)^(q(r−1)). -/
def beginnings (v : Walk L y z) (w : Walk L x y) :
    v.deg+w.deg+(p+q+1)=n → (L.hom x z).X n :=
  Walk.rec (motive:=fun y w => ∀ v : Walk L y z,
      v.deg+w.deg+(p+q+1)=n → (L.hom x z).X n)
    (fun v h => endings f g v (.nil _) (.nil _) (by rw [deg_nil] at h ⊢;omega))
    (fun {_ _ r} a t ih v h =>
      endings f g v (.nil _) (.cons a t) (by rw [deg_nil];omega) +
      twist (q*(r-1)) (ih (v.append (.cons a (.nil _))) (by
        rw [deg_append,deg_cons,deg_nil];rw [deg_cons] at h;omega)))
    w v

theorem beginnings_nil (v : Walk L x z) (h : v.deg+0+(p+q+1)=n) :
    beginnings f g v (.nil x) h = endings f g v (.nil _) (.nil _)
      (by rw [deg_nil];omega) := rfl

theorem beginnings_cons (v : Walk L y z) (a : (L.hom u₀ y).X r) (w : Walk L x u₀)
    (h : v.deg+(r-1+w.deg)+(p+q+1)=n) :
    beginnings f g v (.cons a w) h =
      endings f g v (.nil _) (.cons a w) (by rw [deg_nil,deg_cons];omega) +
      twist (q*(r-1)) (beginnings f g (v.append (.cons a (.nil _))) w
        (by rw [deg_append,deg_cons,deg_nil];omega)) := rfl

def brace : TermsAt L (p+q+1) :=
  fun w e => beginnings f g (.nil _) w (by rw [deg_nil,zero_add];exact e)

def commutator : TermsAt L (p+q+1) :=
  fun w e => brace f g w e - twist (p*q) (brace g f w (by omega))

#print axioms endings
#print axioms beginnings
#print axioms commutator

end Walk
end Table
end HigherReconstruction.PointRecovery.Morita
end
