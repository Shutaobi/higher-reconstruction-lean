import HigherReconstruction.DiagonalWalkColoredBarCells

/-! Unaffected marked slot in the actual colored input bar. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
open DiagonalWeights

set_option maxHeartbeats 560000
universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z d t q₀ : S} {p m q n q₁ r : ℤ}

private theorem append_three (v : Walk L y z) (left : Walk L d y)
    (u : Walk L x d) : v.append (left.append u) = (v.append left).append u := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [append_cons,ih]

/-- A cell that leaves the marked letter alive in its original homogeneous Hom
slot. The sign and both surrounding words are independent of that letter. -/
def unaffected (left : Walk L d y) (a : (Table.hom L t d).X p)
    (u : Walk L x t) (e : ℤ)
    (hk : left.deg+(p-1+u.deg)=m) : ColoredBar.Cell L x y m :=
  ⟨e,left.append (.cons a u),by rw [deg_append,deg_cons,hk]⟩

theorem unaffected_linear (f : TermsAt L r) (hf : Multilinear f)
    (v : Walk L y z) (left : Walk L d y) (u : Walk L x t) (e : ℤ)
    (hk : left.deg+(p-1+u.deg)=m) (h : v.deg+m+r=n) :
    ∃ J : (Table.hom L t d).X p →ₗ[k] (Table.hom L x z).X n,
      ∀ a, ColoredBar.read f v (v.deg+r) (unaffected left a u e hk) h = J a := by
  have hw : (v.append left).deg+(p-1+u.deg)+r=n := by rw [deg_append]; omega
  obtain ⟨J,hJ⟩ := hf (p:=p) (v.append left) u hw
  have hr (a : (Table.hom L t d).X p) :
      ColoredBar.read f v (v.deg+r) (unaffected left a u e hk) h =
        twist (v.deg+r+e) (J a) := by
    rw [← hJ a]
    unfold ColoredBar.read unaffected Slot
    exact congrArg (twist _) (term_congr f (append_three v left (.cons a u)))
  by_cases hs : (v.deg+r+e)%2=0
  · exact ⟨J,fun a => by rw [hr,twist,if_pos hs]⟩
  · refine ⟨-J, fun a => ?_⟩
    change ColoredBar.read f v (v.deg+r) (unaffected left a u e hk) h = -J a
    rw [hr,twist,if_neg hs]

/-- Recursive prefix push: a recursive cell can use an actual unchanged
arrow on its left without losing the same linear witness after reading it. -/
theorem prepend_marked_linear (f : TermsAt L r) (v : Walk L y z)
    (a : (Table.hom L d y).X p) (c : (Table.hom L t q₀).X q → ColoredBar.Cell L x d m)
    (hp : p-1+m=n) (h : v.deg+n+r=q₁)
    (J : (Table.hom L t q₀).X q →ₗ[k] (Table.hom L x z).X q₁)
    (hJ : ∀ b, ColoredBar.read f (v.append (.cons a (.nil d)))
      ((v.append (.cons a (.nil d))).deg+r) (c b)
      (by rw [deg_append,deg_cons,deg_nil]; omega) = J b) :
    ∀ b, ColoredBar.read f v (v.deg+r) (ColoredBar.Cell.prepend a hp (c b)) h = J b := by
  intro b
  exact (ColoredBar.read_prepend f v a hp (c b) h).trans (hJ b)

#print axioms unaffected_linear
#print axioms prepend_marked_linear
end HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
end
