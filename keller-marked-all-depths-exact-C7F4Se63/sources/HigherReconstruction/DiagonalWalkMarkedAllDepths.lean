import HigherReconstruction.DiagonalWalkMarkedDepthOne
import HigherReconstruction.DiagonalWalkMarkedDepthStep

/-! Every actual ordered b₁/b₂ cell has a linear evaluation in a marked
homogeneous arrow. The proof peels the literal fixed-prefix Walk. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked

set_option maxHeartbeats 560000
universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z d t : S} {p n r : ℤ}

/-- The actual signed input-bar sequence with arbitrary fixed prefix and suffix.
There is one ordered linear map per original cell, not just a sum identity. -/
theorem marked_all_depths_list (f : TermsAt L r) (hf : Multilinear f)
    (v : Walk L y z) (left : Walk L d y) (u : Walk L x t)
    (h : v.deg+(left.deg+(p-1+u.deg))+r+1=n) :
    ∃ ws : List ((Table.hom L t d).X p →ₗ[k] (Table.hom L x z).X n),
      ∀ a, (ColoredBar.bCells (left.append (.cons a u))).map
        (fun cell => ColoredBar.read f v (v.deg+r) cell
          (by rw [deg_append,deg_cons]; omega)) = ws.map (fun J => J a) := by
  induction left with
  | nil =>
    exact marked_head_bCells_list (n:=n) f hf v u (by simpa only [deg_nil,zero_add] using h)
  | cons a left ih =>
    cases left with
    | nil =>
      exact marked_depth_one_list (n:=n) f hf v a u (by simpa only [deg_cons,deg_nil,add_zero] using h)
    | cons b left =>
      have hw :
          (v.append (.cons a (.nil _))).deg+((Walk.cons b left).deg+(p-1+u.deg))+r+1=n := by
        simp only [deg_append,deg_cons,deg_nil]
        simp only [deg_cons] at h
        omega
      obtain ⟨ws,hws⟩ := ih (v.append (.cons a (.nil _))) hw
      exact marked_depth_step_list (n:=n) f hf v a b left u
        (by simp only [deg_cons] at h; omega) ws hws

#print axioms marked_all_depths_list
end HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
end
