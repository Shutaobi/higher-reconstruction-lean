import HigherReconstruction.DiagonalWalkMarkedAllDepths
import HigherReconstruction.DiagonalWalkColoredBarScan

/-! Sum of the native input-cell linear witnesses; no outer cuts. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked

set_option maxHeartbeats 560000
universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z d t : S} {p n r : ℤ}

private theorem sum_map_apply {V W : Type v} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ws : List (V →ₗ[k] W)) (a : V) :
    (ws.map (fun J => J a)).sum = ws.sum a := by
  induction ws with
  | nil => rfl
  | cons J ws ih => simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,ih]

theorem marked_input_bar_linear (f : TermsAt L r) (hf : Multilinear f)
    (v : Walk L y z) (left : Walk L d y) (u : Walk L x t)
    (h : v.deg+(left.deg+(p-1+u.deg))+r+1=n) :
    ∃ J : (Table.hom L t d).X p →ₗ[k] (Table.hom L x z).X n,
      ∀ a, ColoredBar.readList f v (v.deg+r) (ColoredBar.bCells (left.append (.cons a u)))
        (by rw [deg_append,deg_cons]; omega) = J a := by
  obtain ⟨ws,hws⟩ := marked_all_depths_list f hf v left u h
  refine ⟨ws.sum,fun a => ?_⟩
  unfold ColoredBar.readList
  exact (congrArg List.sum (hws a)).trans (sum_map_apply ws a)

#print axioms marked_input_bar_linear
end HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
end
