import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphUpLinear31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueSimultaneousCochainKernel31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftActualCochain31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightActualCochainSquare31

/-! Hom-up of the original κ graph carries the two literal zero
restriction equations to the same lifted left and right restrictions.
This is separate from its differential square. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita TableHomLift31
open Table.Walk
universe u v w
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {r : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S

private theorem originalResidueHomLift_zero31 {T : Type w} (L : Table.{u,v,w} k T) (r : ℤ) :
    homLiftActualWalkCochain31 L (0 : multilinearTerms31 L r) =
      (0 : multilinearTerms31 (liftTable L) r) := by
  apply Subtype.ext
  funext x y a
  let e := congrArg (fun i : ℤ => i+r) (homLiftWalkDown_deg31 L a)
  let ev := rawCoeffEval31 (homLiftWalkDown31 L a) e
  change componentEquiv (L.hom x y) (a.deg+r) (ev 0) = 0
  simp only [map_zero]

theorem originalResidueGraphUp_restricts_both_zero31 {f : multilinearTerms31 (G) r}
    (hf : f ∈ originalResidueGraphCochainKernelSpace31 S r) :
    actualWalkPull31.{u,u+1,0,u+1} (originalResidueGraphLeftHomLiftTotal31 S) r
        (originalResidueGraphUpLinear31 S r f) = 0 ∧
      actualWalkPull31.{u,u+1,u+1,u+1} (Table.Graph.rightHomLiftTotal31 (F)) r
        (originalResidueGraphUpLinear31 S r f) = 0 := by
  obtain ⟨hl,hr⟩ := (originalResidueGraphCochainKernel_mem31 S f).mp hf
  constructor
  · have h := originalResidueGraphLeftActualCochainUp31 S f
    rw [hl] at h
    exact h.trans (originalResidueHomLift_zero31
      (Table.single (S.supported.dg.atLabel (originalResidueInSupport31 S))) r)
  · have h := originalResidueGraphRightActualCochainUp31 S f
    rw [hr] at h
    exact h.trans (originalResidueHomLift_zero31 S.supported.dg r)

#print axioms originalResidueGraphUp_restricts_both_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
