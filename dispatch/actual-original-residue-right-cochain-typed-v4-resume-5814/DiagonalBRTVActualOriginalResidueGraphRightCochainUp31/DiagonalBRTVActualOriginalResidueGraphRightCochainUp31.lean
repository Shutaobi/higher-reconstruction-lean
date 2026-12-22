import HigherReconstruction.DiagonalWalkTableHomLiftOneTerms31
import HigherReconstruction.DiagonalWalkActualCochainRestriction31
import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31

/-! Pointwise read of a single actual cochain through the right leg of
the original supported residue graph. The raised output is the existing
Hom up, not a choice of H⁰ representative. The assertion is before
the two Hochschild restriction maps are compared in cohomology. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk TableHomLift31
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {r n : ℤ} {x y : S.supported.Obj}
local notation "G" => originalResidueGraph31 S
private abbrev originalResidueCochainBaseTable31 (S : Singularity k R) := S.supported.dg
local notation "M" => originalResidueCochainBaseTable31 S
local notation "F" => originalResidueFullSingleton31 S

theorem originalResidueGraphRightCochainUp_read31
    (f : multilinearTerms31 (G) r) (w : Table.Walk (liftTable (M)) x y)
    (ew : w.deg + r = n) :
    pull (Table.Graph.rightHomLiftTotal31 (F))
        (homLiftTermsUp31 (G) (rawCoeff31 f.val)) w ew =
      componentEquiv ((M).hom x y) n
        (rawCoeff31 ((actualWalkPull31 (Hoch.right_total (F)) r f).val)
          (homLiftWalkDown31 (M) w)
          ((congrArg (fun j : ℤ => j + r) (homLiftWalkDown_deg31 (M) w)).trans ew)) := by
  have e₀ : (homLiftWalkDown31 (M) w).deg + r = n :=
    (congrArg (fun j : ℤ => j + r) (homLiftWalkDown_deg31 (M) w)).trans ew
  have hu := pull_fits (Table.Graph.rightHomLiftTotal31 (F))
    (homLiftTermsUp31 (G) (rawCoeff31 f.val)) w ew
  change (pull (Table.Graph.rightHomLiftTotal31 (F))
    (homLiftTermsUp31 (G) (rawCoeff31 f.val)) w ew) = _ at hu
  have hl := rawPull31_fits (Hoch.right_total (F)) f.val (homLiftWalkDown31 (M) w) e₀
  change rawCoeff31 ((actualWalkPull31 (Hoch.right_total (F)) r f).val)
    (homLiftWalkDown31 (M) w) e₀ = _ at hl
  rw [hu]
  have e₁ : (homLiftWalkDown31 (G) (w.map (Table.Graph.rightHomLift31 (F)))).deg + r = n := by
    simpa only [homLiftWalkDown_deg31,deg_map] using ew
  have e₂ : ((homLiftWalkDown31 (M) w).map (Table.Graph.right (F))).deg + r = n := by
    simpa only [deg_map] using e₀
  change componentEquiv ((M).hom x y) n (rawCoeff31 f.val
    (homLiftWalkDown31 (G) (w.map (Table.Graph.rightHomLift31 (F)))) e₁) = _
  apply congrArg (fun b : ((M).hom x y).X n => componentEquiv ((M).hom x y) n b)
  exact (term_congr (r:=r) (n:=n) (rawCoeff31 f.val) (ea:=e₁) (eb:=e₂)
    (homLiftWalkDown_right31 (F) w)).trans hl.symm

#print axioms originalResidueGraphRightCochainUp_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
