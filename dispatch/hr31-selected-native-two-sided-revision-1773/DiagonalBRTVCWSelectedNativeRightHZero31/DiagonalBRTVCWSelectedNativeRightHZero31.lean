import HigherReconstruction.DiagonalBRTVSelectedNativeTateResolution31
import HigherReconstruction.DiagonalBRTVCWNativePerfectFullEpsilon31
import HigherReconstruction.DiagonalBRTVCWOmegaNativeConeRightHZero31
import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstLocalization

/-! The actual selected comparison, with its already proved native
perfect cone, has the explicitly constructed right inverse in the
same full SY H⁰. The only remaining hypothesis here is Chen--Wang's
precise first-derived Hom invariance input, not any arbitrary
projection or statement identifying the original marked model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedSYNativeInverse31

open CategoryTheory BoundedCoh StalkBounded
open DiagonalTower (Chain)
open DiagonalClasses (H cls onH)
open BoundedSingularHom (cochain Limit thetaCycle differential CW73FirstDerivedHomInvariant31
  nativePerfect_full_epsilon31 nativePerfect_full_epsilon_d31)
open BoundedSingularPostStage (postFullChain31)
open OmegaNativeConeInverse31 (coneMarkedArrowChain31 coneSY_pεi_cycle31 coneSY_pεi_right_HZero31)
open BoundedQuotient (selectedNativeCone31 selectedNativeCone31_perfect_actual)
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

theorem selectedConeMarkedArrow_same31 :
    coneMarkedArrowChain31 (f₀).val (f₀).property = SelectedFirstLocalization.selectedArrow s h hb := by
  calc
    _ = BoundedCoh.chainFromCycle (A:=A₀) (B:=B₀)
        (SelectedQInput.selectedCycle s h hb).val
        (SelectedQInput.selectedCycle s h hb).property := rfl
    _ = _ := (SelectedFirstLocalization.selected_chain_of_cycle s h hb).symm

include h in
def selectedSYRightInverse31 (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    H (cochain k B₀ A₀) 0 := by
  let K := NativeCone31.cone (f₀).val (f₀).property
  have hK : nativePerfectK31 R K := selectedNativeCone31_perfect_actual k s h hb hF
  exact cls (cochain k B₀ A₀) 0
    (coneSY_pεi_cycle31 k (f₀).val (f₀).property (nativePerfect_full_epsilon31 k R hCW K hK)
      (nativePerfect_full_epsilon_d31 k R hCW K hK))

theorem selectedSYRightInverse_class31 (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    onH (postFullChain31 k (A:=B₀) (B:=A₀) (C:=B₀) (SelectedFirstLocalization.selectedArrow s h hb)) 0
        (selectedSYRightInverse31 k s h hb hCW hF) =
      cls (cochain k B₀ B₀) 0 (thetaCycle k (A:=B₀) (B:=B₀) (Chain.id (B₀).cochain)) := by
  rw [← selectedConeMarkedArrow_same31]
  unfold selectedSYRightInverse31
  exact coneSY_pεi_right_HZero31 k (f₀).val (f₀).property _ _

#print axioms selectedConeMarkedArrow_same31
#print axioms selectedSYRightInverse31
#print axioms selectedSYRightInverse_class31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedSYNativeInverse31
end
