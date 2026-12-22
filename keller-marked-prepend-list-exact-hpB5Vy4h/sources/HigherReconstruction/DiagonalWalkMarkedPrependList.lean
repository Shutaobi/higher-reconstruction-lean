import HigherReconstruction.DiagonalWalkColoredBarCells

/-! Positive-depth input-bar steps on the native labelled list. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
open DiagonalWeights

set_option maxHeartbeats 560000
universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z d t c : S} {p q m n l r : ℤ}

/-- The list-level recursive prepend step preserves each signed evaluation,
not just the sum. The recursive list and its linear witnesses keep their order. -/
theorem prepend_tail_read_list (f : TermsAt L r) (v : Walk L y z)
    (a : (Table.hom L d y).X p) (cs : List (ColoredBar.Cell L x d m))
    (hp : p-1+m=q) (h : v.deg+q+r=n) :
    ((cs.map (ColoredBar.Cell.prepend a hp)).map
      (fun b => ColoredBar.read f v (v.deg+r) b h)) =
    cs.map (fun b => ColoredBar.read f (v.append (.cons a (.nil d)))
      ((v.append (.cons a (.nil d))).deg+r) b
      (by rw [deg_append,deg_cons,deg_nil]; omega)) := by
  induction cs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,ColoredBar.read_prepend,ih]

theorem prepend_tail_witness_list (f : TermsAt L r) (v : Walk L y z)
    (a : (Table.hom L d y).X p)
    (cs : (Table.hom L t c).X l → List (ColoredBar.Cell L x d m))
    (hp : p-1+m=q) (h : v.deg+q+r=n)
    (js : List ((Table.hom L t c).X l →ₗ[k] (Table.hom L x z).X n))
    (hj : ∀ b, (cs b).map
      (fun cell => ColoredBar.read f (v.append (.cons a (.nil d)))
        ((v.append (.cons a (.nil d))).deg+r) cell
        (by rw [deg_append,deg_cons,deg_nil]; omega)) = js.map (fun J => J b)) :
    ∀ b, (((cs b).map (ColoredBar.Cell.prepend a hp)).map
        (fun cell => ColoredBar.read f v (v.deg+r) cell h)) = js.map (fun J => J b) := by
  intro b
  exact (prepend_tail_read_list f v a (cs b) hp h).trans (hj b)

#print axioms prepend_tail_read_list
#print axioms prepend_tail_witness_list
end HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
end
