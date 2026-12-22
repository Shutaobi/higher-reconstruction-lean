import HigherReconstruction.DiagonalBRTVBoundedQuotientFirstThetaBoundary31
import HigherReconstruction.DiagonalBRTVSYStalkFreeLineContraction31

/-!
A concrete boundary check, not the zero stalk: the rank-one free
coherent stalk with its specified stage-one singular primitive.
Agreement on this one arrow is exactly the statement that the given
target projection kills the free stalk's identity in H-zero.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
open PointRecovery.Morita (Category)
open DiagonalClasses (cycles cls H)
open SYStalk
universe u
variable (k R : Type u) [Field k] [CommRing R] [Algebra k R]
variable {S : Category.{u,u,u+1} k} (P : Projection R S)

local notation "L₀" => FreeLineContraction31.freeLine R
local notation "W₀" => GenericLimitHZero.cochainWindow k L₀ L₀

theorem freeLineStageZero_identity_zero31 :
    SelectedFirstTheta.stageZeroClass k (FirstTheta.identity k L₀) = 0 := by
  have heq : SelectedFirstTheta.stageZeroClass k (FirstTheta.identity k L₀) =
      SelectedFirstTheta.stageZeroClass k (0 : FirstTheta.Closed k L₀ L₀) := by
    apply (firstThetaStageZero_eq_iff_boundary31
      (FirstTheta.identity k L₀) (0 : FirstTheta.Closed k L₀ L₀)).mpr
    refine ⟨FreeLineContraction31.epsInLimit k R, ?_⟩
    change (W₀).d (-1) (FreeLineContraction31.epsInLimit k R) =
      GenericLimit.jZero k L₀ L₀ 0 (atZero k (M:=L₀) (N:=L₀) (LinearMap.id : R →ₗ[R] R)) -
        GenericLimit.jZero k L₀ L₀ 0 (0 : Row k L₀ L₀ 0)
    rw [FreeLineContraction31.epsInLimit_d k R, map_zero, sub_zero]
  refine heq.trans ?_
  let z : cycles W₀ 0 :=
    ⟨GenericLimit.jZero k L₀ L₀ 0 (0 : FirstTheta.Closed k L₀ L₀).val,
      LinearMap.mem_ker.mpr (by
        rw [GenericLimitHZero.stageZero_square, LinearMap.mem_ker.mp
          ((0 : FirstTheta.Closed k L₀ L₀).property), map_zero])⟩
  change cls W₀ 0 z = 0
  have hz : z = 0 := by
    apply Subtype.ext
    change GenericLimit.jZero k L₀ L₀ 0 (0 : Row k L₀ L₀ 0) = 0
    exact map_zero _
  rw [hz, map_zero]

theorem freeLineProjection_boundaryCheck31
    (ρ : H W₀ 0 →+ S.dg.Hom (P.atModule L₀) (P.atModule L₀) 0) :
    ρ (SelectedFirstTheta.stageZeroClass k (FirstTheta.identity k L₀)) =
        firstThetaProjectH031 (M:=L₀) (N:=L₀) P (FirstTheta.identity k L₀) ↔
      S.dg.ident (P.atModule L₀) = 0 := by
  rw [freeLineStageZero_identity_zero31 k R, map_zero, firstThetaProject_id31]
  constructor <;> intro h <;> exact h.symm

#print axioms freeLineStageZero_identity_zero31
#print axioms freeLineProjection_boundaryCheck31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
