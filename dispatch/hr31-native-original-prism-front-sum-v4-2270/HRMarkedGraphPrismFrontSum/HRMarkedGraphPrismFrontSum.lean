import HigherReconstruction.HRMarkedGraphPrismExterior
import HigherReconstruction.HRMarkedGraphPrismExteriorPass
import HigherReconstruction.HRMarkedRelativeWalkFaces
import HigherReconstruction.HRMarkedGeneralCupCutTraceFixedPrefix
import HigherReconstruction.HRMarkedGeneralCupCutLinear

/-!
# The entire original cut sum of front faces

At the initial cut the true seam first acts by the unit of the
ordinary endpoint. Every later cut is uniquely a cut of the same
tail with the original first arrow prepended. The latter terms
sum to the actual relative front action on the prism.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x z : S} {r n : ℤ}
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000

def auditPrismRelative (f : TermsAt (glue F) r) : AuditAlongTerms F (r-1) :=
  fun {_ _ n'} u _ => auditSeamPrism F f u n'

def auditPrismFrontCut (f : TermsAt (glue F) r) (n : ℤ) (C : AuditLiteralCut L x z) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  if H : C.pre.deg+C.tail.deg+r=n then
    -twist C.pre.deg (front f (auditSeamAtCut F C) (n:=n)
      (by rw [audit_seam_at_cut_weight]; omega))
  else 0

private theorem auditPrismFrontWordCongr (f : TermsAt (glue F) r)
    {i j : S ⊕ T} {a b : Walk (glue F) i j}
    {ha : a.deg+r+1=n} {hb : b.deg+r+1=n} (H : a=b) :
    front f a ha = front f b hb := by
  subst b
  rfl

theorem audit_prism_front_initial_cut (f : TermsAt (glue F) r)
    (u : Walk L x z) (h : u.deg+r=n) :
    auditPrismFrontCut F f n (⟨z,.nil z,u⟩ : AuditLiteralCut L x z) =
      -twist r (f ((u.map F).map (right F)) (n:=n) (by rw [deg_map,deg_map,h])) := by
  unfold auditPrismFrontCut
  have H : (Walk.nil (L:=L) z).deg+u.deg+r=n := by rw [deg_nil,zero_add,h]
  rw [dif_pos H]
  change -twist 0 (front f (.cons (y:=.inr (F.obj z)) (seam F z).val ((u.map F).map (right F)))
    (n:=n) (by rw [deg_cons,deg_map,deg_map]; omega)) = _
  simpa only [twist,Int.zero_emod,if_pos rfl] using
    audit_original_graph_prism_initial_exterior F f u h

private theorem audit_prism_front_cut_sum_cons {i j : S} {p : ℤ}
    (f : TermsAt (glue F) r) (a : (L.hom i j).X p) (u : Walk L x i)
    (h : (Walk.cons a u).deg+r=n) :
    ((audit_literal_cut_trace (.nil j) (Walk.cons a u)).map (auditPrismFrontCut F f n)).sum =
      auditAlongFront F (auditPrismRelative F f) (Walk.cons a u) (n:=n) (by omega) -
        twist r (show (M.hom (F.obj x) (F.obj j)).X n from
          f (((Walk.cons a u).map F).map (right F)) (n:=n) (by rw [deg_map,deg_map,h])) := by
  let V := Walk.cons (y:=i) (z:=j) a (.nil i)
  let W : Walk L x j := .cons a u
  let m := u.deg+(r-1)
  have e : p+m=n := by
    have hh := h
    rw [deg_cons] at hh
    dsimp only [m]
    omega
  let A : (M.hom (F.obj x) (F.obj i)).X m →ₗ[k] (M.hom (F.obj x) (F.obj j)).X n :=
    M.m e (F.push i j p a)
  let fs := fun C : AuditLiteralCut L x i => auditSeamPrismPiece F f m C
  let gs := fun C : AuditLiteralCut L x i => auditPrismFrontCut F f n (C.withFixedPrefix V)
  let kk := fun c : (M.hom (F.obj x) (F.obj i)).X m => twist ((r-1)*(p-1)) (A c)
  have pt : ∀ C ∈ audit_literal_cut_trace (.nil i) u, gs C=kk (fs C) := by
    intro C hC
    have h₁ := audit_literal_cut_trace_weight (.nil i) u C hC
    rw [deg_nil,zero_add] at h₁
    have h₂ : C.pre.deg+C.tail.deg+(r-1)=m := by rw [h₁]
    let B := C.withFixedPrefix V
    have hd : B.pre.deg=p-1+C.pre.deg := by
      change (V.append C.pre).deg=p-1+C.pre.deg
      dsimp only [V]
      rw [deg_append,deg_cons,deg_nil,add_zero]
    have hb : B.pre.deg+B.tail.deg+r=n := by
      rw [hd]
      change p-1+C.pre.deg+C.tail.deg+r=n
      dsimp only [m] at h₂
      omega
    have H : auditSeamAtCut F B =
        Walk.cons (L:=glue F) (y:=.inl i) (z:=.inl j) ((left F).push i j p a) (auditSeamAtCut F C) := rfl
    have HE : front f (auditSeamAtCut F B) (n:=n)
          (by rw [audit_seam_at_cut_weight]; omega) =
        front f (Walk.cons (L:=glue F) (y:=.inl i) (z:=.inl j)
          ((left F).push i j p a) (auditSeamAtCut F C)) (n:=n)
          (by rw [deg_cons,audit_seam_at_cut_weight]; omega) :=
      auditPrismFrontWordCongr F f H
    change auditPrismFrontCut F f n B = kk (fs C)
    unfold auditPrismFrontCut
    rw [dif_pos hb,hd,HE]
    exact audit_prism_exterior_front_pass F f a C h₂ e
  have T := audit_literal_cut_fold_transport (audit_literal_cut_trace (.nil i) u) fs gs kk
    (by simp [kk,A,DiagonalEnriched.twist_zero])
    (fun a b => by simp only [kk,map_add,audit_cup_twist_add]) pt
  have EV := audit_literal_cut_trace_fixed_prefix V (Walk.nil (L:=L) i) u
  have hV : V.append (Walk.nil (L:=L) i) = V := rfl
  rw [hV] at EV
  change auditPrismFrontCut F f n (⟨j,.nil j,W⟩ : AuditLiteralCut L x j) +
    ((audit_literal_cut_trace V u).map (auditPrismFrontCut F f n)).sum =
    kk (auditSeamPrism F f u m) -
      twist r (show (M.hom (F.obj x) (F.obj j)).X n from
        f ((W.map F).map (right F)) (n:=n) (by rw [deg_map,deg_map,h]))
  rw [EV,List.map_map]
  change auditPrismFrontCut F f n (⟨j,.nil j,W⟩ : AuditLiteralCut L x j) +
    ((audit_literal_cut_trace (.nil i) u).map gs).sum = _
  rw [T,audit_prism_front_initial_cut F f W h]
  change -twist r (show (M.hom (F.obj x) (F.obj j)).X n from
        f ((W.map F).map (right F)) (n:=n) (by rw [deg_map,deg_map,h])) +
    kk (auditSeamPrism F f u m) = _
  abel


theorem audit_prism_front_cut_sum (f : TermsAt (glue F) r) (w : Walk L x z) (h : w.deg+r=n) :
    ((audit_literal_cut_trace (.nil z) w).map (auditPrismFrontCut F f n)).sum =
      auditAlongFront F (auditPrismRelative F f) w (n:=n) (by omega) -
        twist r (show (M.hom (F.obj x) (F.obj z)).X n from
          f ((w.map F).map (right F)) (n:=n) (by rw [deg_map,deg_map,h])) := by
  cases w with
  | nil =>
    change auditPrismFrontCut F f n (⟨x,.nil x,.nil x⟩ : AuditLiteralCut L x x)+0 =
      (0 : (M.hom (F.obj x) (F.obj x)).X n) - _
    rw [add_zero,zero_sub,audit_prism_front_initial_cut F f (.nil x) h]
  | cons a u => exact audit_prism_front_cut_sum_cons F f a u h

#print axioms audit_prism_front_initial_cut
#print axioms audit_prism_front_cut_sum
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
