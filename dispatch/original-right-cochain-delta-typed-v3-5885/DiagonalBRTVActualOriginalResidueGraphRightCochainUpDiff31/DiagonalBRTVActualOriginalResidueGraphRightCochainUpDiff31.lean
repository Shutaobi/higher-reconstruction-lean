import HigherReconstruction.DiagonalWalkTableHomLiftActualDiffAt31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightCochainUp31

/-! Compare precisely the two differential readings on the old κ-graph
right leg, on one actual multilinear cochain and a lowered word.
This does not assert the other leg or a marked Hochschild equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk TableHomLift31
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {r n : ℤ} {x y : S.supported.Obj}
local notation "G" => originalResidueGraph31 S
private abbrev originalResidueDiffBaseTable31 (S : Singularity k R) :
    Table.{u,u,u+1} k S.supported.Obj := S.supported.dg
local notation "M" => originalResidueDiffBaseTable31 S
local notation "F" => originalResidueFullSingleton31 S

theorem originalResidueGraphRightCochainUp_diffAt31
    (f : multilinearTerms31 (G) r) (w : Table.Walk (liftTable (M)) x y)
    (h : w.deg+r=n) :
    rawCoeff31 ((multilinearDiff31 (liftTable (M)) r
      (actualWalkPull31.{u,u+1,u+1,u+1} (Table.Graph.rightHomLiftTotal31 (F)) r
        (homLiftActualWalkCochain31 (G) f))).val)
      w (show w.deg+(r+1)=n+1 by omega) =
        componentEquiv ((M).hom x y) (n+1)
          (rawCoeff31 ((actualWalkPull31.{u,u,u+1,u+1} (Hoch.right_total (F)) (r+1)
            (multilinearDiff31 (G) r f)).val) (homLiftWalkDown31 (M) w)
            (show (homLiftWalkDown31 (M) w).deg+(r+1)=n+1 by
              rw [homLiftWalkDown_deg31]; omega)) := by
  let q := Table.Graph.rightHomLiftTotal31 (F)
  let a : Table.Walk (liftTable (G)) (.inr x) (.inr y) :=
    w.map (Table.Graph.rightHomLift31 (F))
  let f₁ := multilinearDiff31 (G) r f
  let fUp := multilinearDiff31 (liftTable (G)) r (homLiftActualWalkCochain31 (G) f)
  have hw : w.deg+(r+1)=n+1 := by omega
  have ha : a.deg+r=n := by simpa only [a,deg_map] using h
  have ha₁ : a.deg+(r+1)=n+1 := by omega
  rw [actualWalkPull31_comm.{u,u+1,u+1,u+1}]
  have hr := rawPull31_fits q fUp.val w hw
  change rawCoeff31 ((actualWalkPull31.{u,u+1,u+1,u+1} q (r+1) fUp).val) w hw =
    rawCoeff31 fUp.val a ha₁ at hr
  have hd := homLiftActualWalkDiff_at31 (G) f a ha
  change rawCoeff31 fUp.val a ha₁ =
    homLiftTermsUp31 (G) (rawCoeff31 f₁.val) a ha₁ at hd
  have hup := pull_fits q (homLiftTermsUp31 (G) (rawCoeff31 f₁.val)) w hw
  change pull q (homLiftTermsUp31 (G) (rawCoeff31 f₁.val)) w hw =
    homLiftTermsUp31 (G) (rawCoeff31 f₁.val) a ha₁ at hup
  exact hr.trans (hd.trans (hup.symm.trans (originalResidueGraphRightCochainUp_read31 S f₁ w hw)))

#print axioms originalResidueGraphRightCochainUp_diffAt31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
