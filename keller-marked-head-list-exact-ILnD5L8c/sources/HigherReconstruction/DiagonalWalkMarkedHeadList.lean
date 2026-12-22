import HigherReconstruction.DiagonalWalkMarkedDerivative
import HigherReconstruction.DiagonalWalkMarkedCollapse

/-! The literal b₁/b₂ evaluation sequence when the mark is the current head. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
open DiagonalWeights

set_option maxHeartbeats 560000
universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z d t : S} {p m q n r : ℤ}

/-- The unchanged marked head stays live in every recursive tail cell.
The linear witnesses preserve the order of the actual tail list. -/
theorem marked_head_tail_list (f : TermsAt L r) (hf : Multilinear f)
    (v : Walk L y z) (cs : List (ColoredBar.Cell L x d m))
    (hk : p-1+m=q) (h : v.deg+q+r=n) :
    ∃ ws : List ((Table.hom L d y).X p →ₗ[k] (Table.hom L x z).X n),
      ∀ a, ((cs.map (ColoredBar.Cell.prepend a hk)).map
        (fun c => ColoredBar.read f v (v.deg+r) c h)) = ws.map (fun J => J a) := by
  induction cs with
  | nil => exact ⟨[], fun _ => rfl⟩
  | cons b bs ih =>
    have hm : (Walk.nil (L:=L) y).deg+(p-1+b.word.deg)=q := by
      rw [deg_nil,zero_add,b.degree,hk]
    obtain ⟨J,hJ⟩ := unaffected_linear f hf v (.nil y) b.word (p-1+b.exponent) hm h
    obtain ⟨js,hjs⟩ := ih
    refine ⟨J::js, fun a => ?_⟩
    simp only [List.map_cons,hjs]
    apply congrArg (fun j => j :: js.map (fun K => K a))
    exact hJ a

/-- The native cons equation and the generic tail witness choose the same
target degree; the explicit native and arithmetic equality proofs are irrelevant. -/
private theorem native_head_tail_read (f : TermsAt L r) (v : Walk L y z)
    (a : (Table.hom L d y).X p) (u : Walk L x d)
    (_h : v.deg+(p-1+u.deg)+r+1=n)
    (hk : p-1+(u.deg+1)=p-1+u.deg+1)
    (hn : v.deg+(p-1+u.deg+1)+r=n) :
    ((ColoredBar.bCells u).map (ColoredBar.Cell.prepend a
      (by rw [deg_cons]; omega))).map
        (fun c : ColoredBar.Cell L x y ((Walk.cons a u).deg+1) =>
          ColoredBar.read f v (v.deg+r) c (by rw [deg_cons]; omega)) =
    ((ColoredBar.bCells u).map (ColoredBar.Cell.prepend a hk)).map
        (fun c => ColoredBar.read f v (v.deg+r) c hn) := rfl

/-- The complete literal evaluation sequence for b₁/b₂ when the mark
is at the head: derivative, then optional first pair, then shifted tail. -/
theorem marked_head_bCells_list (f : TermsAt L r) (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L x d)
    (h : v.deg+(p-1+u.deg)+r+1=n) :
    ∃ ws : List ((Table.hom L d y).X p →ₗ[k] (Table.hom L x z).X n),
      ∀ a, ((ColoredBar.bCells (.cons a u)).map
        (fun c => ColoredBar.read f v (v.deg+r) c (by rw [deg_cons]; omega))) =
        ws.map (fun J => J a) := by
  obtain ⟨J,hJ⟩ := derivative_head_linear f hf v u h
  have hk : p-1+(u.deg+1)=p-1+u.deg+1 := by omega
  have hn : v.deg+(p-1+u.deg+1)+r=n := by omega
  obtain ⟨js,hjs⟩ := marked_head_tail_list f hf v (ColoredBar.bCells u) hk hn
  cases u with
  | nil =>
    refine ⟨J::js, fun a => ?_⟩
    rw [ColoredBar.bCells_cons]
    simp only [ColoredBar.headPair,List.nil_append,List.map_cons,hJ]
    exact congrArg (List.cons (J a)) ((native_head_tail_read f v a (.nil _) h hk hn).trans (hjs a))
  | cons b u =>
    obtain ⟨B,hB⟩ := collapse_first_linear (n:=n) f hf v b u (by simpa only [deg_cons] using h)
    refine ⟨J::B::js, fun a => ?_⟩
    rw [ColoredBar.bCells_cons]
    simp only [ColoredBar.headPair,List.cons_append,List.nil_append,List.map_cons,hJ]
    have hp (a : (Table.hom L d y).X p) := ColoredBar.read_product (n:=n) f v a b u
      (by simpa only [deg_cons] using h)
    rw [hp a,hB a]
    exact congrArg (fun tail => J a :: B a :: tail)
      ((native_head_tail_read f v a (.cons b u) h hk hn).trans (hjs a))

#print axioms marked_head_tail_list
#print axioms marked_head_bCells_list
end HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
end
