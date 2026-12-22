import HigherReconstruction.HRMarkedGraphFullPrismPushRhs31
import HigherReconstruction.HRMarkedGraphFullPrismTerms31
import HigherReconstruction.HRMarkedActualGraphPrismAllWords

/-! The all-degree form of the original 2632 full-prism boundary.
The checked seam, intervening words, and restriction maps stay fixed.
Only the genuine parity of the original cochain degree is retained. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk PointRecovery.Morita.Hoch DiagonalWeights
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)

theorem auditFullPrism_restrictedBoundary21 (q : Total F)
    {r : ℤ} (c : Walk.Cycle (glue F) r)
    {X Y : S} {n : ℤ} (w : Walk L X Y) (hw : w.deg+(r-1)=n) :
    (L.hom X Y).d n (auditFullPrismTerms31 F q c.terms w hw) -
      rhs (auditFullPrismTerms31 F q c.terms) w (congrArg (·+1) hw) =
    twist r ((Cycle.restrict (left_total F) c).terms w (n:=n+1) (by omega) -
      (Cycle.restrict q (Cycle.restrict (right_total F) c)).terms w (n:=n+1) (by omega)) := by
  let t : TermsAt L (r-1) := auditFullPrismTerms31 F q c.terms
  have h₀ : w.deg+r=n+1 := by omega
  have h₁ : w.deg+(r-1)+1=n+1 := congrArg (·+1) hw
  let rs : AuditAlongTerms F (r-1) := auditPrismRelative F c.terms
  let ts : AuditAlongTerms F (r-1) := auditAlongPushTerms31 F t
  have ha : Eq (α:=AuditAlongTerms F (r-1)) rs ts := by
    funext U V m u hu
    exact (auditFullPrismTerms_push31 F q c.terms u hu).symm
  let l := Cycle.restrict (left_total F) c
  let j := Cycle.restrict (right_total F) c
  let d₀ := Cycle.restrict q j
  have hl : l.terms w h₀ =
      c.terms (w.map (left F)) (by rw [deg_map,h₀]) :=
    Cycle.restrict_eq (left_total F) c w h₀
  have hr₁ := Cycle.restrict_eq q j w h₀
  have hr₂ : j.terms (w.map F) (n:=n+1) (by rw [deg_map,h₀]) =
      c.terms ((w.map F).map (right F)) (by rw [deg_map,deg_map,h₀]) :=
    Cycle.restrict_eq (right_total F) c (w.map F) (by rw [deg_map,h₀])
  have hr := hr₁.trans hr₂
  let E := (M.hom (F.obj X) (F.obj Y)).X (n+1)
  let a : E := F.push X Y (n+1) (c.terms (w.map (left F)) (by rw [deg_map,h₀]))
  let b : E := c.terms ((w.map F).map (right F)) (by rw [deg_map,deg_map,h₀])
  let d : E := (M.hom (F.obj X) (F.obj Y)).d n (auditSeamPrism F c.terms w n)
  let z : E := auditAlongRhs F rs w h₁
  have H : d - z = twist r (a-b) :=
    audit_actual_graph_prism_closed_all_words F c w hw
  have hz : z = F.push X Y (n+1) (rhs (L:=L) t w h₁) :=
    (congrArg (fun e : AuditAlongTerms F (r-1) => auditAlongRhs F e w h₁) ha).trans
      (audit_along_rhs_push31 F t w h₁)
  have hd : d = F.push X Y (n+1) ((L.hom X Y).d n (t w hw)) := by
    exact ((deriv_map F (t w hw)).trans
      (congrArg ((M.hom (F.obj X) (F.obj Y)).d n)
        (auditFullPrismTerms_push31 F q c.terms w hw))).symm
  have hA : a = F.push X Y (n+1) (l.terms w h₀) :=
    congrArg (F.push X Y (n+1)) hl.symm
  have hB : b = F.push X Y (n+1) (d₀.terms w h₀) := hr.symm
  change (L.hom X Y).d n (t w hw) - rhs t w h₁ =
    twist r (l.terms w h₀ - d₀.terms w h₀)
  apply (q X Y (n+1)).injective
  calc
    _ = d-z := (map_sub (F.push X Y (n+1)) _ _).trans
      (congrArg₂ (fun e f : E => e-f) hd.symm hz.symm)
    _ = twist r (a-b) := H
    _ = twist r (F.push X Y (n+1) (l.terms w h₀ - d₀.terms w h₀)) :=
      congrArg (fun e : E => twist r e)
        ((congrArg₂ (fun e f : E => e-f) hA hB).trans
          (map_sub (F.push X Y (n+1)) _ _).symm)
    _ = _ := (twist_map (F.push X Y (n+1)) r _).symm

#print axioms auditFullPrism_restrictedBoundary21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
