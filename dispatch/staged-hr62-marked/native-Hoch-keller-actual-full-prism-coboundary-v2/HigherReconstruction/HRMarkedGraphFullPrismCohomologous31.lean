import HigherReconstruction.HRMarkedGraphFullPrismPushRhs31
import HigherReconstruction.HRMarkedGraphFullPrismTerms31
import HigherReconstruction.HRMarkedActualGraphPrismAllWords

/-! Transport the actual all-word seam boundary through the same strict
pointwise full embedding. No replacement model or arbitrary transfer. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk PointRecovery.Morita.Hoch DiagonalWeights
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)

theorem auditFullPrism_cohomologous31 (q : Total F) (c : Walk.Cycle (glue F) 0) :
    Cohomologous (Cycle.restrict (left_total F) c)
      (Cycle.restrict q (Cycle.restrict (right_total F) c)) := by
  let t : TermsAt L (-1) := auditFullPrismTerms31 F q c.terms
  refine ⟨t,auditFullPrismTerms_linear31 F q c.terms c.linear,?_⟩
  intro X Y n w hw
  have h₀ : w.deg+0=n+1 := by omega
  have h₁ : w.deg+(-1)+1=n+1 := congrArg (·+1) hw
  let rs : AuditAlongTerms F (-1) := auditPrismRelative F c.terms
  let ts : AuditAlongTerms F (-1) := auditAlongPushTerms31 F t
  have ha : Eq (α:=AuditAlongTerms F (-1)) rs ts := by
    funext U V m u hu
    exact (auditFullPrismTerms_push31 F q c.terms u hu).symm
  let l := Cycle.restrict (left_total F) c
  let r := Cycle.restrict (right_total F) c
  have hl : F.push X Y (n+1) (l.terms w h₀) =
      c.terms (w.map (left F)) (by rw [deg_map,h₀]) :=
    Cycle.restrict_eq (left_total F) c w h₀
  have hr₁ := Cycle.restrict_eq q r w h₀
  have hr₂ : r.terms (w.map F) (n:=n+1) (by rw [deg_map,h₀]) =
      c.terms ((w.map F).map (right F)) (by rw [deg_map,deg_map,h₀]) :=
    Cycle.restrict_eq (right_total F) c (w.map F) (by rw [deg_map,h₀])
  have hr := hr₁.trans hr₂
  let E := (M.hom (F.obj X) (F.obj Y)).X (n+1)
  let a : E := F.push X Y (n+1) (c.terms (w.map (left F)) (by rw [deg_map,h₀]))
  let b : E := c.terms ((w.map F).map (right F)) (by rw [deg_map,deg_map,h₀])
  let d : E := (M.hom (F.obj X) (F.obj Y)).d n (auditSeamPrism F c.terms w n)
  let z : E := auditAlongRhs F rs w h₁
  have H : d - z = twist 0 (a-b) :=
    audit_actual_graph_prism_closed_all_words F c w hw
  have hz : z = F.push X Y (n+1) (rhs (L:=L) t w h₁) :=
    (congrArg (fun e : AuditAlongTerms F (-1) => auditAlongRhs F e w h₁) ha).trans
      (audit_along_rhs_push31 F t w h₁)
  have hd : d = F.push X Y (n+1) ((L.hom X Y).d n (t w hw)) := by
    exact ((deriv_map F (t w hw)).trans
      (congrArg ((M.hom (F.obj X) (F.obj Y)).d n)
        (auditFullPrismTerms_push31 F q c.terms w hw))).symm
  have hA : a = F.push X Y (n+1) (l.terms w h₀) :=
    congrArg (F.push X Y (n+1)) hl.symm
  have hB : b = F.push X Y (n+1) ((Cycle.restrict q r).terms w h₀) := hr.symm
  have hSign : twist (0:ℤ) (a-b) = a-b := by simp [DiagonalWeights.twist]
  rw [hSign,hd,hz,hA,hB] at H
  apply (q X Y (n+1)).injective
  simpa only [map_sub] using H.symm

#print axioms auditFullPrism_cohomologous31
end HigherReconstruction.PointRecovery.Morita.Table.Graph
