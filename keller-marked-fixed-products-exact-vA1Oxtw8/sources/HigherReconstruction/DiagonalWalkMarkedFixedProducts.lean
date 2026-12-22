import HigherReconstruction.DiagonalWalkMarkedUnaffected
import HigherReconstruction.DiagonalWalkMarkedCollapseRight

/-! Positive-depth input-bar steps on the native labelled list. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
open DiagonalWeights

set_option maxHeartbeats 560000
universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z d t c b₀ : S} {p q m n l r : ℤ}

/-- At depth one the fixed head pairs with the marked second letter. -/
theorem product_second_read_linear (f : TermsAt L r) (hf : Multilinear f)
    (v : Walk L y z) (a : (Table.hom L d y).X p) (u : Walk L x t)
    (h : v.deg+(p-1+(q-1+u.deg))+r+1=n) :
    ∃ J : (Table.hom L t d).X q →ₗ[k] (Table.hom L x z).X n,
      ∀ b, ColoredBar.read f v (v.deg+r) (ColoredBar.product a b u)
        (by rw [deg_cons,deg_cons]; omega) = J b := by
  obtain ⟨J,hJ⟩ := collapse_second_linear f hf v a u h
  exact ⟨J,fun b => (ColoredBar.read_product f v a b u h).trans (hJ b)⟩

/-- At larger depth b₂ changes only the two fixed head letters. -/
theorem product_before_mark_read_linear (f : TermsAt L r) (hf : Multilinear f)
    (v : Walk L y z) (a : (Table.hom L d y).X p) (b : (Table.hom L b₀ d).X q)
    (left : Walk L c b₀) (u : Walk L x t)
    (h : v.deg+(p-1+(q-1+(left.deg+(l-1+u.deg))))+r+1=n) :
    ∃ J : (Table.hom L t c).X l →ₗ[k] (Table.hom L x z).X n,
      ∀ j, ColoredBar.read f v (v.deg+r)
        (ColoredBar.product a b (left.append (.cons j u)))
        (by rw [deg_cons,deg_cons,deg_append,deg_cons]; omega) = J j := by
  let pre := Walk.cons (L.m rfl a b) left
  have hp : pre.deg+(l-1+u.deg)=(p+q)-1+(left.deg+(l-1+u.deg)) := by
    change ((p+q)-1+left.deg)+(l-1+u.deg)=_
    omega
  have hn : v.deg+((p+q)-1+(left.deg+(l-1+u.deg)))+r=n := by omega
  obtain ⟨J,hJ⟩ := unaffected_linear f hf v pre u (p-1) hp hn
  refine ⟨J,fun j => ?_⟩
  calc
    _ = ColoredBar.read f v (v.deg+r) (unaffected pre j u (p-1) hp) hn := by
      unfold ColoredBar.read ColoredBar.product unaffected
      exact congrArg (twist _) (term_congr f (by simp only [pre,append_cons]))
    _ = J j := hJ j

#print axioms product_second_read_linear
#print axioms product_before_mark_read_linear
end HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
end
