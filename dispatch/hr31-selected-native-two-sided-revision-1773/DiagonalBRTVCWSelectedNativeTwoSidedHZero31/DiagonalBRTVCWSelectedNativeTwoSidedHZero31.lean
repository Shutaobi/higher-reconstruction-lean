import HigherReconstruction.DiagonalBRTVCWSelectedNativeRightHZero31
import HigherReconstruction.DiagonalBRTVCWOmegaNativeConeTwoSidedHZero31

/-! The one genuinely selected same augmentation, with its proved
native perfect cone, has both full SY H⁰ inverse equations, for the
very same canonical representative used by the right-only leaf.
The precise Chen--Wang first-derived Hom preservation is the only
comparison input; no original marked S-image is asserted here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedSYNativeInverse31
open CategoryTheory BoundedCoh StalkBounded
open DiagonalTower (Chain)
open DiagonalClasses (cls onH)
open BoundedSingularHom (cochain thetaCycle CW73FirstDerivedHomInvariant31)
open BoundedSingularPre (preFullChain)
open BoundedSingularPostStage (postFullChain31)
open OmegaNativeConeInverse31 (coneSY_same_inverse_HZero31)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable {I : Type u} [Fintype I] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "A₀" => object (s.cokernel (point hb))
local notation "B₀" => object (Coh.residue R)
local notation "f₀" => ordinary (s.comparison h hb)
local notation "σ" => SelectedFirstLocalization.selectedArrow s h hb

theorem selectedSYTwoSidedHZero_actual31 (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    let a := selectedSYRightInverse31 k s h hb hCW hF
    onH (preFullChain k (A:=A₀) (B:=B₀) (C:=A₀) σ) 0 a =
        cls (cochain k A₀ A₀) 0 (thetaCycle k (A:=A₀) (B:=A₀) (Chain.id (A₀).cochain)) ∧
      onH (postFullChain31 k (A:=B₀) (B:=A₀) (C:=B₀) σ) 0 a =
        cls (cochain k B₀ B₀) 0 (thetaCycle k (A:=B₀) (B:=B₀) (Chain.id (B₀).cochain)) := by
  dsimp only
  rw [← selectedConeMarkedArrow_same31]
  unfold selectedSYRightInverse31
  exact coneSY_same_inverse_HZero31 k (f₀).val (f₀).property _ _

#print axioms selectedSYTwoSidedHZero_actual31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedSYNativeInverse31
end
