import HigherReconstruction.DiagonalWalkMarkedHeadList
import HigherReconstruction.DiagonalWalkMarkedPrependList
import HigherReconstruction.DiagonalWalkMarkedFixedProducts

/-! Literal signed b₁/b₂ list with one fixed arrow preceding the mark. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked

set_option maxHeartbeats 560000
universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z d t : S} {p q n r : ℤ}

theorem marked_depth_one_list (f : TermsAt L r) (hf : Multilinear f)
    (v : Walk L y z) (a : (Table.hom L d y).X p) (u : Walk L x t)
    (h : v.deg+(p-1+(q-1+u.deg))+r+1=n) :
    ∃ js : List ((Table.hom L t d).X q →ₗ[k] (Table.hom L x z).X n),
      ∀ b, (ColoredBar.bCells (.cons a (.cons b u))).map
        (fun cell => ColoredBar.read f v (v.deg+r) cell
          (by rw [deg_cons,deg_cons]; omega)) = js.map (fun J => J b) := by
  let w := v.append (.cons a (.nil d))
  have hw : w.deg+(q-1+u.deg)+r+1=n := by
    dsimp only [w]
    rw [deg_append,deg_cons,deg_nil]
    omega
  obtain ⟨ws,hws⟩ := marked_head_bCells_list f hf w u hw
  have hk : p-1+((q-1+u.deg)+1)=(p-1+(q-1+u.deg))+1 := by omega
  have hn : v.deg+((p-1+(q-1+u.deg))+1)+r=n := by omega
  let cs (b : (Table.hom L t d).X q) :
      List (ColoredBar.Cell L x d ((q-1+u.deg)+1)) :=
    ColoredBar.bCells (.cons b u)
  have htail := prepend_tail_witness_list f v a cs hk hn ws hws
  obtain ⟨B,hB⟩ := product_second_read_linear f hf v a u h
  have hd : v.deg+(p-1+((Walk.nil (L:=L) d).deg+(q-1+u.deg)))+r+1=n := by
    rw [deg_nil,zero_add]
    exact h
  obtain ⟨D,hD⟩ := derivative_before_mark_linear f hf v a (.nil d) u hd
  refine ⟨D::B::ws, fun b => ?_⟩
  rw [ColoredBar.bCells_cons]
  simp only [ColoredBar.headPair,List.cons_append,List.nil_append,List.map_cons]
  have hDb :
      ColoredBar.read f v (v.deg+r) (ColoredBar.derivative a (.cons b u))
        (by rw [deg_cons,deg_cons]; omega) = D b := hD b
  rw [hDb,hB b]
  exact congrArg (fun tail => D b :: B b :: tail) (htail b)

#print axioms marked_depth_one_list
end HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
end
