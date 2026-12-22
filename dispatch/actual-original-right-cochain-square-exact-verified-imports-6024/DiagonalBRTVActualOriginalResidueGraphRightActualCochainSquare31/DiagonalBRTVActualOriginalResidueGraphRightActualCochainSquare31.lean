import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightCochainUp31
import HigherReconstruction.DiagonalWalkTableHomLiftActualCochain31

/-! The actual whole multilinear right restriction of the original
κ graph commutes with its literal Hom lift. No differential,
cycle quotient, or alternate marked graph is needed for this
square. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita TableHomLift31
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {r : ℤ}

private abbrev originalResidueRightActualCochainTable31 (S : Singularity k R) :
    Table.{u,u,u+1} k S.supported.Obj := S.supported.dg
local notation "D₀" => originalResidueRightActualCochainTable31 S
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S

theorem originalResidueGraphRightActualCochainUp31
    (f : multilinearTerms31 (G) r) :
    actualWalkPull31.{u,u+1,u+1,u+1} (Table.Graph.rightHomLiftTotal31 (F)) r
        (homLiftActualWalkCochain31 (G) f) =
      homLiftActualWalkCochain31 (D₀)
        (actualWalkPull31.{u,u,u+1,u+1} (Hoch.right_total (F)) r f) := by
  apply Subtype.ext
  funext x y w
  let q := Table.Graph.rightHomLiftTotal31 (F)
  let a : Table.Walk (liftTable (G)) (.inr x) (.inr y) :=
    w.map (Table.Graph.rightHomLift31 (F))
  let fUp := homLiftActualWalkCochain31 (G) f
  let fR := actualWalkPull31.{u,u,u+1,u+1} (Hoch.right_total (F)) r f
  let hw : w.deg+r=w.deg+r := rfl
  have ha : a.deg+r=w.deg+r := by simpa only [a,deg_map] using hw
  have h₁ := rawPull31_fits q fUp.val w hw
  change rawCoeff31 ((actualWalkPull31.{u,u+1,u+1,u+1} q r fUp).val) w hw =
    rawCoeff31 fUp.val a ha at h₁
  have h₂ := congrArg
    (fun t : TermsAt (liftTable (G)) r => t (x:=.inr x) (y:=.inr y) (n:=w.deg+r) a ha)
    (homLiftActualWalkCochain_coeff31 (G) f)
  change rawCoeff31 fUp.val a ha =
    homLiftTermsUp31 (G) (rawCoeff31 f.val) a ha at h₂
  have h₃ := pull_fits q (homLiftTermsUp31 (G) (rawCoeff31 f.val)) w hw
  change pull q (homLiftTermsUp31 (G) (rawCoeff31 f.val)) w hw =
    homLiftTermsUp31 (G) (rawCoeff31 f.val) a ha at h₃
  have h₄ := originalResidueGraphRightCochainUp_read31 S f w hw
  have hd : (homLiftWalkDown31 (D₀) w).deg+r=w.deg+r :=
    congrArg (fun i : ℤ => i+r) (homLiftWalkDown_deg31 (D₀) w)
  have h₅ := congrArg
    (fun t : TermsAt (liftTable (D₀)) r => t (x:=x) (y:=y) (n:=w.deg+r) w hw)
    (homLiftActualWalkCochain_coeff31 (D₀) fR)
  change rawCoeff31 (homLiftActualWalkCochain31 (D₀) fR).val w hw =
    componentEquiv ((D₀).hom x y) (w.deg+r)
      (rawCoeff31 fR.val (homLiftWalkDown31 (D₀) w) hd) at h₅
  exact h₁.trans (h₂.trans (h₃.symm.trans (h₄.trans h₅.symm)))

#print axioms originalResidueGraphRightActualCochainUp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
