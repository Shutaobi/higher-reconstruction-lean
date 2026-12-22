import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.HRMarkedActualGraphPrismAllWords
import HigherReconstruction.HRMarkedGraphFullPrismTerms31

/-! The two literal restrictions of an arbitrary degree-zero cocycle
on the actual residue graph differ by the original all-word seam
coboundary. No abstract Hochschild lift is used. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Table DiagonalWeights
open Table.Walk Table.Graph PointRecovery.Morita.Hoch
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)

private abbrev residueGraphEndTable31 (T : Singularity k R) :=
  Table.single (T.supported.dg.atLabel (originalResidueInSupport31 T))

def originalResidueGraphLeftCycle31 (c : Walk.Cycle (originalResidueGraph31 S) 0) : Walk.Cycle (residueGraphEndTable31 S) 0 :=
  Cycle.restrict (left_total (originalResidueFullSingleton31 S)) c

def originalResidueGraphRightCycle31 (c : Walk.Cycle (originalResidueGraph31 S) 0) :
    Walk.Cycle (S.supported.dg) 0 :=
  Cycle.restrict (right_total (originalResidueFullSingleton31 S)) c

private theorem originalResidueAlongRhs_eq31 {r n : ℤ} {X Y : Unit}
    (f : TermsAt (residueGraphEndTable31 S) r) (w : Walk (residueGraphEndTable31 S) X Y) (h : w.deg+r+1=n) :
    auditAlongRhs (originalResidueFullSingleton31 S) (fun {_ _ _} u hu => f u hu) w h = rhs f w h :=
  rfl

theorem originalResidueGraph_cohomologous31 (c : Walk.Cycle (originalResidueGraph31 S) 0) :
    Cohomologous (originalResidueGraphLeftCycle31 S c)
      (Cycle.restrict (originalResidueTotal31 S) (originalResidueGraphRightCycle31 S c)) := by
  let t : TermsAt (residueGraphEndTable31 S) (-1) := auditFullPrismTerms31 (originalResidueFullSingleton31 S) (originalResidueTotal31 S) c.terms
  refine ⟨t,auditFullPrismTerms_linear31 (originalResidueFullSingleton31 S) (originalResidueTotal31 S) c.terms c.linear,?_⟩
  intro X Y n w hw
  have h₀ : w.deg+0=n+1 := by omega
  have h₁ : w.deg+(-1)+1=n+1 := congrArg (·+1) hw
  let rs : AuditAlongTerms (originalResidueFullSingleton31 S) (-1) :=
    auditPrismRelative (originalResidueFullSingleton31 S) c.terms
  let ts : AuditAlongTerms (originalResidueFullSingleton31 S) (-1) := fun {_ _ _} u hu => t u hu
  have ha : Eq (α:=AuditAlongTerms (originalResidueFullSingleton31 S) (-1)) rs ts := by
    funext U V m u hu
    exact (auditFullPrismTerms_push31 (originalResidueFullSingleton31 S) (originalResidueTotal31 S) c.terms u hu).symm
  have hd : t w hw = auditSeamPrism (originalResidueFullSingleton31 S) c.terms w n :=
    auditFullPrismTerms_push31 (originalResidueFullSingleton31 S) (originalResidueTotal31 S) c.terms w hw
  have hl : (originalResidueGraphLeftCycle31 S c).terms w h₀ =
      c.terms (w.map (left (originalResidueFullSingleton31 S))) (by rw [deg_map,h₀]) :=
    Cycle.restrict_eq (left_total (originalResidueFullSingleton31 S)) c w h₀
  let cw := originalResidueGraphRightCycle31 S c
  have hr₁ : (Cycle.restrict (originalResidueTotal31 S) cw).terms w h₀ = cw.terms (w.map (originalResidueFullSingleton31 S)) (by rw [deg_map,h₀]) :=
    Cycle.restrict_eq (originalResidueTotal31 S) cw w h₀
  have hr₂ : cw.terms (w.map (originalResidueFullSingleton31 S)) (n:=n+1) (by rw [deg_map,h₀]) =
      c.terms ((w.map (originalResidueFullSingleton31 S)).map (right (originalResidueFullSingleton31 S))) (by rw [deg_map,deg_map,h₀]) :=
    Cycle.restrict_eq (right_total (originalResidueFullSingleton31 S)) c (w.map (originalResidueFullSingleton31 S)) (by rw [deg_map,h₀])
  have hr := hr₁.trans hr₂
  let F := originalResidueFullSingleton31 S
  let E := (S.supported.dg.hom (F.obj X) (F.obj Y)).X (n+1)
  let a : E := F.push X Y (n+1) (c.terms (w.map (left F)) (by rw [deg_map,h₀]))
  let b : E := c.terms ((w.map F).map (right F)) (by rw [deg_map,deg_map,h₀])
  let d : E := (S.supported.dg.hom (F.obj X) (F.obj Y)).d n (auditSeamPrism F c.terms w n)
  let z : E := auditAlongRhs F rs w h₁
  have H : d - z = twist 0 (a-b) :=
    audit_actual_graph_prism_closed_all_words F c w hw
  have hz : z = (rhs (L:=residueGraphEndTable31 S) t w h₁ : E) :=
    (congrArg (fun e : AuditAlongTerms F (-1) => auditAlongRhs F e w h₁) ha).trans
      (originalResidueAlongRhs_eq31 S t w h₁)
  have hd' : d = ((residueGraphEndTable31 S).hom X Y).d n (t w hw) :=
    congrArg (((residueGraphEndTable31 S).hom X Y).d n) hd.symm
  have hA : a = (originalResidueGraphLeftCycle31 S c).terms w h₀ := hl.symm
  have hB : b = (Cycle.restrict (originalResidueTotal31 S) cw).terms w h₀ := hr.symm
  have hSign : twist (0:ℤ) (a-b) = a-b := by simp [DiagonalWeights.twist]
  rw [hSign,hd',hz,hA,hB] at H
  exact H.symm

#print axioms originalResidueGraph_cohomologous31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
