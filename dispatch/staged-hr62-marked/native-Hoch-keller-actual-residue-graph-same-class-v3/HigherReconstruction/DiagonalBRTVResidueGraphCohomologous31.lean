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
    auditAlongRhs (originalResidueFullSingleton31 S) (fun {_ _ n'} u hu => f u hu) w h = rhs f w h :=
  rfl

theorem originalResidueGraph_cohomologous31 (c : Walk.Cycle (originalResidueGraph31 S) 0) :
    Cohomologous (originalResidueGraphLeftCycle31 S c)
      (Cycle.restrict (originalResidueTotal31 S) (originalResidueGraphRightCycle31 S c)) := by
  let t : TermsAt (residueGraphEndTable31 S) (-1) := auditFullPrismTerms31 (originalResidueFullSingleton31 S) (originalResidueTotal31 S) c.terms
  refine ⟨t,auditFullPrismTerms_linear31 (originalResidueFullSingleton31 S) (originalResidueTotal31 S) c.terms c.linear,?_⟩
  intro X Y n w hw
  have h₀ : w.deg+0=n+1 := by omega
  have h₁ : w.deg+(-1)+1=n+1 := congrArg (·+1) hw
  have ha : auditPrismRelative (originalResidueFullSingleton31 S) c.terms = (fun {_ _ n'} u hu => t u hu : AuditAlongTerms (originalResidueFullSingleton31 S) (-1)) := by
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
  have H := audit_actual_graph_prism_closed_all_words (originalResidueFullSingleton31 S) c w hw
  change (((residueGraphEndTable31 S)).hom X Y).d n (auditSeamPrism (originalResidueFullSingleton31 S) c.terms w n) -
      auditAlongRhs (originalResidueFullSingleton31 S) (auditPrismRelative (originalResidueFullSingleton31 S) c.terms) w h₁ =
    twist 0 (c.terms (w.map (left (originalResidueFullSingleton31 S))) (n:=n+1) (by rw [deg_map,h₀]) -
      c.terms ((w.map (originalResidueFullSingleton31 S)).map (right (originalResidueFullSingleton31 S))) (n:=n+1) (by rw [deg_map,deg_map,h₀])) at H
  rw [← hd,ha,originalResidueAlongRhs_eq31,DiagonalEnriched.twist_zero,← hl,← hr] at H
  exact H.symm

#print axioms originalResidueGraph_cohomologous31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
