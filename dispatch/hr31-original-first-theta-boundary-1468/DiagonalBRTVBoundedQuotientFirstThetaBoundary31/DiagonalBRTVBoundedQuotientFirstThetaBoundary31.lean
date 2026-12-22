import HigherReconstruction.DiagonalBRTVBoundedQuotientFirstThetaProjectionH031
import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstTheta
import HigherReconstruction.DiagonalCohomology

/-!
The boundary test for the actual singular Yoneda three-degree window.
The reference row is a closed first Yoneda row, but its equality is
tested after the stage-zero injection by an actual singular primitive.
The target projection can agree with a descent only if it respects
this relation on the two specific inputs.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
open PointRecovery.Morita (Category)
open DiagonalClasses (H cycles cls cls_eq)
open SYStalk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {S : Category.{u,u,u+1} k} (P : Projection R S) {M N : Coh R}

local notation "W₀" => GenericLimitHZero.cochainWindow k M N

theorem firstThetaStageZero_eq_iff_boundary31 (a b : FirstTheta.Closed k M N) :
    SelectedFirstTheta.stageZeroClass k a = SelectedFirstTheta.stageZeroClass k b ↔
      ∃ w : (W₀).X (-1), (W₀).d (-1) w =
        GenericLimit.jZero k M N 0 a.val - GenericLimit.jZero k M N 0 b.val := by
  let z (c : FirstTheta.Closed k M N) : cycles W₀ 0 :=
    ⟨GenericLimit.jZero k M N 0 c.val, LinearMap.mem_ker.mpr (by
      rw [GenericLimitHZero.stageZero_square, LinearMap.mem_ker.mp c.property, map_zero])⟩
  let y : (W₀).X ((-1:ℤ)+1) := by
    change (W₀).X 0
    exact GenericLimit.jZero k M N 0 a.val - GenericLimit.jZero k M N 0 b.val
  change cls W₀ 0 (z a) = cls W₀ 0 (z b) ↔ _
  exact (cls_eq (z a) (z b)).trans
    (DiagonalEnriched.boundary_at (D:=W₀) (n:=(-1:ℤ)) y)

/-- A definite mismatch of the old projection on a true singular
boundary would rule out even a degree-zero descent at these endpoints. -/
theorem firstThetaProjection_boundaryObstruction31 (a b : FirstTheta.Closed k M N)
    (w : (W₀).X (-1)) (hw : (W₀).d (-1) w =
      GenericLimit.jZero k M N 0 a.val - GenericLimit.jZero k M N 0 b.val)
    (hne : firstThetaProjectH031 (M:=M) (N:=N) P a ≠ firstThetaProjectH031 (M:=M) (N:=N) P b) :
    ¬ ∃ ρ : H W₀ 0 →+ S.dg.Hom (P.atModule M) (P.atModule N) 0,
      ∀ c : FirstTheta.Closed k M N,
        ρ (SelectedFirstTheta.stageZeroClass k c) = firstThetaProjectH031 (M:=M) (N:=N) P c := by
  rintro ⟨ρ,hρ⟩
  have hsame := (firstThetaStageZero_eq_iff_boundary31 a b).mpr ⟨w,hw⟩
  exact hne ((hρ a).symm.trans ((congrArg (fun c => ρ c) hsame).trans (hρ b)))

#print axioms firstThetaStageZero_eq_iff_boundary31
#print axioms firstThetaProjection_boundaryObstruction31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
