import HigherReconstruction.DiagonalWalkMarkedDerivative
import HigherReconstruction.DiagonalWalkMarkedPrependList
import HigherReconstruction.DiagonalWalkMarkedFixedProducts
import HigherReconstruction.DiagonalWalkMarkedCellTransport

/-! The genuine positive-depth transition on the original ordered bCells list. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked

set_option maxHeartbeats 560000
universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z d t c e : S} {p q l n r : ℤ}

/-- If the marked family behind two fixed head arrows already has
an ordered witness after peeling the first arrow, the exact bCells list
at the original prefix has one. The intermediate words need not be pure. -/
theorem marked_depth_step_list (f : TermsAt L r) (hf : Multilinear f)
    (v : Walk L y z) (a : (Table.hom L d y).X p) (b : (Table.hom L e d).X q)
    (left : Walk L c e) (u : Walk L x t)
    (h : v.deg+(p-1+(q-1+(left.deg+(l-1+u.deg))))+r+1=n)
    (ws : List ((Table.hom L t c).X l →ₗ[k] (Table.hom L x z).X n))
    (hw : ∀ j, (ColoredBar.bCells (.cons b (left.append (.cons j u)))).map
      (fun cell => ColoredBar.read f (v.append (.cons a (.nil d)))
        ((v.append (.cons a (.nil d))).deg+r) cell
        (by rw [deg_append,deg_cons,deg_nil,deg_cons,deg_append,deg_cons]; omega)) =
      ws.map (fun J => J j)) :
    ∃ js : List ((Table.hom L t c).X l →ₗ[k] (Table.hom L x z).X n),
      ∀ j, (ColoredBar.bCells (.cons a (.cons b (left.append (.cons j u))))).map
        (fun cell => ColoredBar.read f v (v.deg+r) cell
          (by rw [deg_cons,deg_cons,deg_append,deg_cons]; omega)) =
        js.map (fun J => J j) := by
  let m := q-1+(left.deg+(l-1+u.deg))
  have hk : p-1+(m+1)=(p-1+m)+1 := by omega
  have hn : v.deg+(p-1+m+1)+r=n := by dsimp only [m]; omega
  let es (j : (Table.hom L t c).X l) :
      (Walk.cons b (left.append (.cons j u))).deg+1=m+1 :=
    marked_suffix_degree b left j u
  let cs (j : (Table.hom L t c).X l) : List (ColoredBar.Cell L x d (m+1)) :=
    transportCells (es j) (ColoredBar.bCells (.cons b (left.append (.cons j u))))
  have ht := prepend_tail_witness_list f v a cs hk hn ws
    (fun j => (marked_suffix_read_normalized f (v.append (.cons a (.nil d)))
      b left j u
      (by rw [deg_append,deg_cons,deg_nil,deg_cons,deg_append,deg_cons]; omega)
      (by rw [deg_append,deg_cons,deg_nil]; dsimp only [m] at hn; omega)).trans (hw j))
  obtain ⟨B,hB⟩ := product_before_mark_read_linear f hf v a b left u h
  have hd : v.deg+(p-1+((Walk.cons b left).deg+(l-1+u.deg)))+r+1=n := by
    rw [deg_cons]
    omega
  obtain ⟨D,hD⟩ := derivative_before_mark_linear f hf v a (.cons b left) u hd
  refine ⟨D::B::ws, fun j => ?_⟩
  rw [ColoredBar.bCells_cons]
  simp only [ColoredBar.headPair,List.cons_append,List.nil_append,List.map_cons]
  have hDj :
      ColoredBar.read f v (v.deg+r) (ColoredBar.derivative a (.cons b (left.append (.cons j u))))
        (by rw [deg_cons,deg_cons,deg_append,deg_cons]; omega) = D j := hD j
  rw [hDj,hB j]
  have ef : (Walk.cons a (.cons b (left.append (.cons j u)))).deg+1=p-1+m+1 := by
    rw [deg_cons]
    have he := es j
    omega
  have hb := transportCells_prepend_read f v a (es j) ef
    (ColoredBar.bCells (.cons b (left.append (.cons j u))))
    (by simp only [deg_cons,deg_append]; omega) hk
    (by rw [deg_cons,deg_cons,deg_append,deg_cons]; omega) hn
  exact congrArg (fun tail => D j :: B j :: tail) (hb.symm.trans (ht j))

#print axioms marked_depth_step_list
end HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
end
