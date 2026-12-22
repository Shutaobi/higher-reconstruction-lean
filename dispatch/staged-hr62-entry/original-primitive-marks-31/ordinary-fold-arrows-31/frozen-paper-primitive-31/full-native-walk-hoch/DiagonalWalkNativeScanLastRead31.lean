import HigherReconstruction.DiagonalWalkNativeStructureOuterPrefix31
import HigherReconstruction.DiagonalWalkScanLast31

/-! The last-output scan really selects the last original arrow, with
all preceding letters retained in their true native multiplication
order. This is not an approximation by a bounded word length. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d t : S} {p q r n : ℤ}
set_option maxHeartbeats 1410000
set_option synthInstance.maxHeartbeats 150000

theorem finalFace_prefixCongr31 (f : TermsAt L r) (a : (L.hom x y).X q)
    {v v' : Walk L y z} (h : v.deg+(q-1+0)+r+1=n)
    (h' : v'.deg+(q-1+0)+r+1=n) (e : v=v') :
    finalFace f v a h=finalFace f v' a h' := by
  subst v'
  rfl

theorem lastStep_appendOne_zero31 (f : TermsAt L r) (v : Walk L y z)
    (b : (L.hom d y).X p) (u : Walk L t d) (a : (L.hom x t).X q)
    (h : v.deg+(p-1+(u.append (.cons a (.nil x))).deg)+r+1=n) :
    lastStep31 f v b (u.append (.cons a (.nil x))) h=0 := by
  cases u <;> rfl

theorem scanLast_appendOne31 (f : TermsAt L r) (a : (L.hom x y).X q) (u : Walk L y d) :
    ∀ {z : S} (v : Walk L d z) (h : v.deg+(u.append (.cons a (.nil x))).deg+r+1=n),
      scanLast31 f v (u.append (.cons a (.nil x))) h =
        finalFace f (v.append u) a (by
          rw [deg_append]
          rw [deg_append,deg_cons,deg_nil] at h
          omega) := by
  induction u with
  | nil =>
      intro z v h
      change scanLast31 f v (.cons a (.nil x)) h=_
      rw [scanLast31_cons,lastStep31_nil,scanLast31_nil,add_zero]
      exact finalFace_prefixCongr31 f a h _ (nativeWalk_append_right_nil31 v).symm
  | @cons t d p b u ih =>
      intro z v h
      let v' := v.append (.cons b (.nil t))
      let u' := u.append (.cons a (.nil x))
      have h₀ : v.deg+(p-1+u'.deg)+r+1=n := h
      have he : v'.deg+u'.deg+r+1=n := by
        change (v.append (.cons b (.nil t))).deg+u'.deg+r+1=n
        rw [deg_append,deg_cons,deg_nil]
        omega
      have e : v'.append u=v.append (.cons b u) :=
        nativeWalk_append_assoc31 v (.cons b (.nil t)) u
      calc
        _ = lastStep31 f v b u' h₀+scanLast31 f v' u' he := scanLast31_cons f v b u' h₀
        _ = scanLast31 f v' u' he := by rw [lastStep_appendOne_zero31,zero_add]
        _ = finalFace f (v'.append u) a (by
          rw [deg_append]
          change v'.deg+(u.append (.cons a (.nil x))).deg+r+1=n at he
          rw [deg_append,deg_cons,deg_nil] at he
          omega) := ih v' he
        _ = _ := finalFace_prefixCongr31 f a _ _ e

#print axioms finalFace_prefixCongr31
#print axioms lastStep_appendOne_zero31
#print axioms scanLast_appendOne31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
