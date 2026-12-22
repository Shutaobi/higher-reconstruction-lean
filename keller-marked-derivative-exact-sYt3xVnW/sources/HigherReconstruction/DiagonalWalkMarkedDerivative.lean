import HigherReconstruction.DiagonalWalkMarkedUnaffected

/-! The two literal b₁ cases at a marked input slot. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
open DiagonalWeights

set_option maxHeartbeats 560000
universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z d t c : S} {p q n r : ℤ}

/-- The current letter is marked: b₁ differentiates that very letter. -/
theorem derivative_head_linear (f : TermsAt L r) (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L x d)
    (h : v.deg+(p-1+u.deg)+r+1=n) :
    ∃ J : (Table.hom L d y).X p →ₗ[k] (Table.hom L x z).X n,
      ∀ a, ColoredBar.read f v (v.deg+r) (ColoredBar.derivative a u)
        (by rw [deg_cons]; omega) = J a := by
  have hw : v.deg+((p+1)-1+u.deg)+r=n := by omega
  obtain ⟨J,hJ⟩ := hf (p:=p+1) v u hw
  let M := J.comp ((Table.hom L d y).d p)
  by_cases hs : (v.deg+r+1)%2=0
  · refine ⟨M, fun a => ?_⟩
    change twist (v.deg+r+1) (Slot f v u hw ((Table.hom L d y).d p a)) =
      J ((Table.hom L d y).d p a)
    rw [twist,if_pos hs,hJ]
  · refine ⟨-M, fun a => ?_⟩
    change twist (v.deg+r+1) (Slot f v u hw ((Table.hom L d y).d p a)) =
      -J ((Table.hom L d y).d p a)
    rw [twist,if_neg hs,hJ]

/-- The current letter is fixed: b₁ changes only the left context, with
the mark still at its original Hom slot and the original b₁ exponent. -/
theorem derivative_before_mark_linear (f : TermsAt L r) (hf : Multilinear f)
    (v : Walk L y z) (b : (Table.hom L d y).X q)
    (left : Walk L c d) (u : Walk L x t)
    (h : v.deg+(q-1+(left.deg+(p-1+u.deg)))+r+1=n) :
    ∃ J : (Table.hom L t c).X p →ₗ[k] (Table.hom L x z).X n,
      ∀ a, ColoredBar.read f v (v.deg+r)
        (ColoredBar.derivative b (left.append (.cons a u)))
        (by rw [deg_cons,deg_append,deg_cons]; omega) = J a := by
  let pre := Walk.cons ((Table.hom L d y).d q b) left
  have hp : pre.deg+(p-1+u.deg)=q+(left.deg+(p-1+u.deg)) := by
    change ((q+1)-1+left.deg)+(p-1+u.deg)=_
    omega
  have hn : v.deg+(q+(left.deg+(p-1+u.deg)))+r=n := by omega
  obtain ⟨J,hJ⟩ := unaffected_linear f hf v pre u 1 hp hn
  refine ⟨J, fun a => ?_⟩
  calc
    _ = ColoredBar.read f v (v.deg+r) (unaffected pre a u 1 hp) hn := by
      unfold ColoredBar.read ColoredBar.derivative unaffected
      exact congrArg (twist _) (term_congr f
        (by simp only [pre,append_cons]))
    _ = J a := hJ a

#print axioms derivative_head_linear
#print axioms derivative_before_mark_linear
end HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
end
