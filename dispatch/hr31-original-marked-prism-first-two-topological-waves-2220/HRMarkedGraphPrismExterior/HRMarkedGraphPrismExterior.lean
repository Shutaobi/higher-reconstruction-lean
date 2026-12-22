import HigherReconstruction.DiagonalWalkFaces
import HigherReconstruction.DiagonalGraphSeam

/-!
# Principal exterior faces of the original seam prism, for any word

The initial cut puts the seam first, the terminal cut puts it last.
Their exterior faces retain the literal right pushed word and the
literal left restriction, with signs −(−1)^r and +(−1)^r. This is
not an assumption about the ordinary-chain comparison.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y : S} {r n : ℤ}
set_option maxHeartbeats 2900000
set_option maxRecDepth 7400

theorem audit_original_graph_prism_initial_exterior (f : TermsAt (glue F) r)
    (w : Walk L x y) (h : w.deg+r=n) :
    -front f
        (.cons (y:=.inr (F.obj y)) (seam F y).val ((w.map F).map (right F)))
        (n:=n) (by rw [deg_cons,deg_map,deg_map]; omega) =
      -twist r (f ((w.map F).map (right F)) (n:=n) (by rw [deg_map,deg_map,h])) := by
  have hn : ((w.map F).map (right F)).deg+r=n := by rw [deg_map,deg_map,h]
  cases hn
  let c := f ((w.map F).map (right F)) rfl
  change -twist (r*(0-1)) (M.m (zero_add _) (M.id (F.obj y)) c) = -twist r c
  rw [(M.unit c).1,show r*(0-1) = -r by ring]
  congr 1
  unfold twist
  split <;> split <;> first | omega | rfl

theorem audit_original_graph_prism_terminal_exterior (f : TermsAt (glue F) r)
    (w : Walk L x y) (h : w.deg+r=n) :
    -twist w.deg
        (finalFace f (w.map (left F)) (seam F x).val
          (n:=n) (by rw [deg_map]; omega)) =
      twist r (F.push x y n (f (w.map (left F)) (n:=n) (by rw [deg_map,h]))) := by
  have hn : (w.map (left F)).deg+r=n := by rw [deg_map,h]
  cases hn
  let c := F.push x y ((w.map (left F)).deg+r) (f (w.map (left F)) rfl)
  change -twist w.deg (-twist ((w.map (left F)).deg+r)
      (M.m (add_zero _) c (M.id (F.obj x)))) = twist r c
  rw [(M.unit c).2]
  have E : (w.map (left F)).deg+r=w.deg+r := by rw [deg_map]
  have e : twist ((w.map (left F)).deg+r) c=twist (w.deg+r) c :=
    congrArg (fun i : ℤ => twist i c) E
  rw [e]
  unfold twist
  split <;> split <;> split <;> first | omega | simp

theorem audit_original_graph_prism_exterior_difference (f : TermsAt (glue F) r)
    (w : Walk L x y) (h : w.deg+r=n) :
    let V := (M.hom (F.obj x) (F.obj y)).X n
    let A : V := -front (L:=glue F) f
      (Walk.cons (L:=glue F) (y:=.inr (F.obj y)) (z:=.inl y)
        (seam F y).val ((w.map F).map (right F))) (n:=n)
      (by rw [deg_cons,deg_map,deg_map]; omega)
    let B : V := -twist w.deg (finalFace (L:=glue F) (x:=.inr (F.obj x)) (y:=.inl x) (z:=.inl y)
      f (w.map (left F)) (seam F x).val (n:=n) (by rw [deg_map]; omega))
    let C : V := F.push x y n (f (w.map (left F)) (n:=n) (by rw [deg_map,h]))
    let D : V := f ((w.map F).map (right F)) (n:=n) (by rw [deg_map,deg_map,h])
    A+B=twist r (C-D) := by
  dsimp only
  rw [audit_original_graph_prism_initial_exterior F f w h,
    audit_original_graph_prism_terminal_exterior F f w h]
  let c₀ := F.push x y n (f (w.map (left F)) (n:=n) (by rw [deg_map,h]))
  let d₀ : (M.hom (F.obj x) (F.obj y)).X n :=
    f ((w.map F).map (right F)) (n:=n) (by rw [deg_map,deg_map,h])
  change -twist r d₀ + twist r c₀ = twist r (c₀-d₀)
  by_cases hr : r%2=0
  · simp only [twist,if_pos hr]
    exact (add_comm (-d₀) c₀).trans (sub_eq_add_neg c₀ d₀).symm
  · simp only [twist,if_neg hr,neg_neg,neg_sub]
    exact (sub_eq_add_neg d₀ c₀).symm

#print axioms audit_original_graph_prism_initial_exterior
#print axioms audit_original_graph_prism_terminal_exterior
#print axioms audit_original_graph_prism_exterior_difference
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
