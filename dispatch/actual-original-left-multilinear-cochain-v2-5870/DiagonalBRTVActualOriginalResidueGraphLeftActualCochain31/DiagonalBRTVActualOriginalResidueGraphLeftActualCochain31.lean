import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftHomLift31
import HigherReconstruction.DiagonalWalkTableHomLiftActualCochain31
import HigherReconstruction.DiagonalWalkActualCochainRestriction31

/-! Actual multilinear restriction to the literal κ singleton commutes
with the Hom up of the original graph. Both the graph and its marked
left label are those of the original supported residue construction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita TableHomLift31
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {r n : ℤ} {x y : Unit}

private abbrev originalResidueLeftWalkInput31 (S : Singularity k R) :=
  Table.single (S.supported.dg.atLabel (originalResidueInSupport31 S))
local notation "B" => originalResidueLeftWalkInput31 S
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S

private theorem originalResidueGraphLeftWalkDown31
    (w : Table.Walk (liftTable (B)) x y) :
    homLiftWalkDown31 (G) (w.map (originalResidueGraphLeftHomLift31 S)) =
      (homLiftWalkDown31 (B) w).map (Table.Graph.left (F)) := by
  induction w with
  | nil => rfl
  | @cons y₁ z₁ p a w ih =>
    cases y₁
    cases z₁
    change Table.Walk.cons
        ((componentEquiv ((G).hom (.inl ()) (.inl ())) p).symm
          ((originalResidueGraphLeftHomLift31 S).push () () p a))
        (homLiftWalkDown31 (G) (w.map (originalResidueGraphLeftHomLift31 S))) =
      Table.Walk.cons
        ((Table.Graph.left (F)).push () () p ((componentEquiv ((B).hom () ()) p).symm a))
        ((homLiftWalkDown31 (B) w).map (Table.Graph.left (F)))
    exact congrArg₂ (fun a w => Table.Walk.cons a w)
      (originalResidueGraphLeftHomLift_push_down31 S p a) ih

private theorem originalResidueGraphLeftCochainUp_at31
    (f : multilinearTerms31 (G) r) (w : Table.Walk (liftTable (B)) x y)
    (h : w.deg+r=n) :
    rawCoeff31 ((actualWalkPull31.{u,u+1,0,u+1} (originalResidueGraphLeftHomLiftTotal31 S) r
      (homLiftActualWalkCochain31 (G) f)).val) w h =
      componentEquiv ((B).hom x y) n
        (rawCoeff31 ((actualWalkPull31.{u,u,0,u+1} (Hoch.left_total (F)) r f).val)
          (homLiftWalkDown31 (B) w)
          ((congrArg (fun j : ℤ => j+r) (homLiftWalkDown_deg31 (B) w)).trans h)) := by
  let wUp : Table.Walk (liftTable (G)) (.inl x) (.inl y) :=
    w.map (originalResidueGraphLeftHomLift31 S)
  let w₀ := homLiftWalkDown31 (B) w
  let fUp := homLiftActualWalkCochain31 (G) f
  have hUp : wUp.deg+r=n := by simpa only [wUp,deg_map] using h
  have h₀ : w₀.deg+r=n :=
    (congrArg (fun j : ℤ => j+r) (homLiftWalkDown_deg31 (B) w)).trans h
  have hu := rawPull31_fits (originalResidueGraphLeftHomLiftTotal31 S) fUp.val w h
  change rawCoeff31 ((actualWalkPull31.{u,u+1,0,u+1} (originalResidueGraphLeftHomLiftTotal31 S) r fUp).val) w h =
    rawCoeff31 fUp.val wUp hUp at hu
  have hread := congrArg (fun u : TermsAt (liftTable (G)) r => u wUp hUp)
    (homLiftActualWalkCochain_coeff31 (G) f)
  have hl := rawPull31_fits (Hoch.left_total (F)) f.val w₀ h₀
  have hbase : (w₀.map (Table.Graph.left (F))).deg+r=n := by simpa only [deg_map] using h₀
  change rawCoeff31 ((actualWalkPull31.{u,u,0,u+1} (Hoch.left_total (F)) r f).val) w₀ h₀ =
    rawCoeff31 f.val (w₀.map (Table.Graph.left (F))) hbase at hl
  have hdown : (homLiftWalkDown31 (G) wUp).deg+r=n := by
    simpa only [homLiftWalkDown_deg31] using hUp
  have hm := term_congr (r:=r) (n:=n) (rawCoeff31 f.val) (ea:=hdown) (eb:=hbase)
    (originalResidueGraphLeftWalkDown31 S w)
  exact hu.trans (hread.trans (congrArg
    (fun b : ((B).hom x y).X n => componentEquiv ((B).hom x y) n b) (hm.trans hl.symm)))

theorem originalResidueGraphLeftActualCochainUp31 (f : multilinearTerms31 (G) r) :
    actualWalkPull31.{u,u+1,0,u+1} (originalResidueGraphLeftHomLiftTotal31 S) r (homLiftActualWalkCochain31 (G) f) =
      homLiftActualWalkCochain31 (B) (actualWalkPull31.{u,u,0,u+1} (Hoch.left_total (F)) r f) := by
  apply Subtype.ext
  funext x y w
  exact originalResidueGraphLeftCochainUp_at31 S f w rfl

#print axioms originalResidueGraphLeftActualCochainUp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
