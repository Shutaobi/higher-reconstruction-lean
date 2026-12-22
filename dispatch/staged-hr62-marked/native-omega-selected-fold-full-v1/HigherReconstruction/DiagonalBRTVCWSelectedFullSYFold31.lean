import HigherReconstruction.DiagonalBRTVSYStalkFoldFirstTheta
import HigherReconstruction.DiagonalBRTVCWBoundedSingularPost31

/-! The original coker-Fold and entry augmentation factor the literal
selected Θ on the actual full Ω colimit, not only in the earlier
three-group window. This is a single fixed same-arrow factorization;
no assertion about arbitrary comparison functors is made. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FoldFirstTheta
open CategoryTheory
open DiagonalClasses (cls onH onH_cls)
open StalkBounded (object)
open BoundedSingularHom (cochain thetaCycle)
open BoundedSingularPostStage (postFullChain31 post_singular_theta31)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
universe u
variable {R : Type u} [CommRing R]
variable (k : Type u) {I : Type u} [Field k] [Algebra k R] [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "C₀" => object (s.cokernel (point hb))
local notation "E₀" => object (s.entryCok (Z2.fold (point hb)))
local notation "K₀" => object (Coh.residue R)

theorem selected_fullSY_theta_through_fold_value31 :
    (postFullChain31 k (A:=C₀) (B:=E₀) (C:=K₀) (entryArrow s h hb)).app 0
        (thetaCycle k (A:=C₀) (B:=E₀) (foldArrow s hb)).val =
      (thetaCycle k (A:=C₀) (B:=K₀) (SelectedFirstLocalization.selectedArrow s h hb)).val := by
  exact (post_singular_theta31 k (A:=C₀) (B:=E₀) (C:=K₀) (foldArrow s hb) (entryArrow s h hb)).trans
    (congrArg (fun f : C₀ ⟶ K₀ => (thetaCycle k (A:=C₀) (B:=K₀) f).val)
      (selected_chain_through_fold s h hb).symm)

theorem selected_fullSY_theta_through_fold_HZero31 :
    onH (postFullChain31 k (A:=C₀) (B:=E₀) (C:=K₀) (entryArrow s h hb)) 0
        (cls (cochain k C₀ E₀) 0 (thetaCycle k (A:=C₀) (B:=E₀) (foldArrow s hb))) =
      cls (cochain k C₀ K₀) 0 (thetaCycle k (A:=C₀) (B:=K₀) (SelectedFirstLocalization.selectedArrow s h hb)) := by
  rw [onH_cls]
  apply congrArg (cls (cochain k C₀ K₀) 0)
  exact Subtype.ext (selected_fullSY_theta_through_fold_value31 k s h hb)

#print axioms selected_fullSY_theta_through_fold_value31
#print axioms selected_fullSY_theta_through_fold_HZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FoldFirstTheta
end
