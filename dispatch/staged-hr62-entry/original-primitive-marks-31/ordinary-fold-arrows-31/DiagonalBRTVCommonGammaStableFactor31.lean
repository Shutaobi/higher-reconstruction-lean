import HigherReconstruction.DiagonalBRTVActualGammaProjectiveZero31
import HigherReconstruction.DiagonalBRTVCommonMarkedOrlovProjection31

/-! Apply the previously verified projective-stalk vanishing to this
very same original singularity category. The result concerns actual
ordinary arrows in both Γ/S realizations and does not identify them. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open CategoryTheory
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV
open PointRecovery PointRecovery.Morita
open Periodic
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (D : Common E M K m)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
local notation "𝒢" => D.comparison.originalGammaInSing31 D.free.image
local notation "𝒬" => D.comparison.originalSProjection31

theorem actualGammaProjection_projectiveFactor_zero31 {X Y P : OriginalCohCat31 R}
    [Module.Projective R P.coh.M] (u : X ⟶ P) (v : P ⟶ Y) :
    𝒢.map (u ≫ v) = 0 ∧ 𝒬.map (u ≫ v) = 0 := by
  have hz : D.comparison.singular.model.dg.ident
      (D.comparison.singular.coh.atModule P.coh) = 0 :=
    D.marked.projectiveStalk_ident_zero31 (E.split_nz m) P.coh
  exact D.comparison.originalGammaProjection_factor_zero31 D.free.image hz u v

theorem actualGammaProjection_projectiveStable_eq31 {X Y P : OriginalCohCat31 R}
    [Module.Projective R P.coh.M]
    (f g : X.coh.M →ₗ[R] Y.coh.M) (u : X ⟶ P) (v : P ⟶ Y)
    (he : f-g = (u ≫ v : X ⟶ Y)) :
    𝒢.map (X:=X) (Y:=Y) f = 𝒢.map (X:=X) (Y:=Y) g ∧
      𝒬.map (X:=X) (Y:=Y) f = 𝒬.map (X:=X) (Y:=Y) g := by
  have hz : D.comparison.singular.model.dg.ident
      (D.comparison.singular.coh.atModule P.coh) = 0 :=
    D.marked.projectiveStalk_ident_zero31 (E.split_nz m) P.coh
  exact D.comparison.originalGammaProjection_stable_eq31 D.free.image hz f g u v he

#print axioms actualGammaProjection_projectiveFactor_zero31
#print axioms actualGammaProjection_projectiveStable_eq31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
