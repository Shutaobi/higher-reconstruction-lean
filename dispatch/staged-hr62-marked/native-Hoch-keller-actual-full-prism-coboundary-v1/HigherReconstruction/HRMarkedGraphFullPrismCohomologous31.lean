import HigherReconstruction.HRMarkedGraphFullPrismPushRhs31
import HigherReconstruction.HRMarkedGraphFullPrismTerms31
import HigherReconstruction.HRMarkedActualGraphPrismAllWords

/-! The actual all-word cochain homotopy for the original cut comparison
uses the genuine full embedding. The raw relative result lives in
M(Fx,Fy); degreewise injectivity of the same push brings the exact
boundary back to L, not to a replacement presentation. -/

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
  have hrel : auditPrismRelative F c.terms = auditAlongPushTerms31 F t := by
    funext U V m u hu
    exact (auditFullPrismTerms_push31 F q c.terms u hu).symm
  have hRhs : auditAlongRhs F (auditPrismRelative F c.terms) w h₁ =
      F.push X Y (n+1) (rhs t w h₁) := by
    rw [hrel,audit_along_rhs_push31]
  have hDiff : F.push X Y (n+1) ((L.hom X Y).d n (t w hw)) =
      (M.hom (F.obj X) (F.obj Y)).d n (auditSeamPrism F c.terms w n) :=
    (deriv_map F (t w hw)).trans
      (congrArg ((M.hom (F.obj X) (F.obj Y)).d n) (auditFullPrismTerms_push31 F q c.terms w hw))
  have hl : (Cycle.restrict (left_total F) c).terms w h₀ =
      c.terms (w.map (left F)) (by rw [deg_map,h₀]) :=
    Cycle.restrict_eq (left_total F) c w h₀
  let m := Cycle.restrict (right_total F) c
  have hr₁ := Cycle.restrict_eq q m w h₀
  have hr₂ : m.terms (w.map F) (n:=n+1) (by rw [deg_map,h₀]) =
      c.terms ((w.map F).map (right F)) (by rw [deg_map,deg_map,h₀]) :=
    Cycle.restrict_eq (right_total F) c (w.map F) (by rw [deg_map,h₀])
  have hr := hr₁.trans hr₂
  have H := audit_actual_graph_prism_closed_all_words F c w hw
  change (M.hom (F.obj X) (F.obj Y)).d n (auditSeamPrism F c.terms w n) -
      auditAlongRhs F (auditPrismRelative F c.terms) w h₁ =
    twist 0 (F.push X Y (n+1) (c.terms (w.map (left F)) (by rw [deg_map,h₀])) -
      c.terms ((w.map F).map (right F)) (by rw [deg_map,deg_map,h₀])) at H
  rw [← hDiff,hRhs,DiagonalEnriched.twist_zero,← hl,← hr] at H
  apply (q X Y (n+1)).injective
  simpa only [map_sub] using H.symm

#print axioms auditFullPrism_cohomologous31
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
