import HigherReconstruction.DiagonalWalkColoredBarScan

/-! Exact transport of the actual terminal cut along the fixed prefix. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked

set_option maxHeartbeats 560000
universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z d t : S} {p n r : ℤ}

private theorem terminal_append_nil (a : Walk L x y) : a.append (.nil x)=a := by
  induction a with
  | nil => rfl
  | cons b a ih => simp only [append_cons,ih]

private theorem terminal_append_assoc (a : Walk L y z) (b : Walk L d y)
    (c : Walk L x d) : (a.append b).append c=a.append (b.append c) := by
  induction a with
  | nil => rfl
  | cons a l ih => simp only [append_cons,ih]

private theorem terminal_prefix_eq (f : TermsAt L r) (v w : Walk L y z)
    (u : Walk L x y) (e : v=w) (hv : v.deg+u.deg+r+1=n)
    (hw : w.deg+u.deg+r+1=n) :
    ColoredBar.terminal f v u hv=ColoredBar.terminal f w u hw := by
  cases e
  rfl

/-- For a nonempty suffix, the actual terminal cut peels exactly the whole
fixed prefix, keeping the suffix and its same final arrow. -/
theorem terminal_fixed_prefix (f : TermsAt L r) (v : Walk L y z)
    (left : Walk L d y) (a : (Table.hom L t d).X p) (u : Walk L x t)
    (h : v.deg+(left.deg+(p-1+u.deg))+r+1=n) :
    ColoredBar.terminal f v (left.append (.cons a u))
      (by rw [deg_append,deg_cons]) =
    ColoredBar.terminal f (v.append left) (.cons a u)
      (by rw [deg_append,deg_cons]; omega) := by
  induction left with
  | nil =>
    exact terminal_prefix_eq f v (v.append (.nil _)) (.cons a u)
      (terminal_append_nil v).symm _ _
  | cons b left ih =>
    have hf :
        ColoredBar.terminal (n:=n) f v (.cons b (left.append (.cons a u)))
            (by simp only [deg_cons,deg_append] at h ⊢; omega) =
        ColoredBar.terminal (n:=n) f (v.append (.cons b (.nil _))) (left.append (.cons a u))
            (by simp only [deg_cons,deg_append,deg_nil] at h ⊢; omega) := by
      cases left with
      | nil =>
        exact ColoredBar.terminal_cons_cons f v b a u
          (by simp only [deg_cons,deg_nil] at h; omega)
      | cons c left =>
        exact ColoredBar.terminal_cons_cons f v b c (left.append (.cons a u))
          (by simp only [deg_cons,deg_append] at h ⊢; omega)
    have hn :
        (v.append (.cons b (.nil _))).deg+(left.deg+(p-1+u.deg))+r+1=n := by
      simp only [deg_append,deg_cons,deg_nil] at h ⊢
      omega
    calc
      _ = ColoredBar.terminal (n:=n) f (v.append (.cons b (.nil _)))
            (left.append (.cons a u))
            (by simp only [deg_cons,deg_append,deg_nil] at h ⊢; omega) := hf
      _ = ColoredBar.terminal (n:=n) f ((v.append (.cons b (.nil _))).append left)
            (.cons a u) (by simp only [deg_cons,deg_append] at hn ⊢; omega) :=
          ih (v.append (.cons b (.nil _))) hn
      _ = _ := terminal_prefix_eq (n:=n) f _ _ (.cons a u)
          (terminal_append_assoc v (.cons b (.nil _)) left) _ _

#print axioms terminal_fixed_prefix
end HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
end
