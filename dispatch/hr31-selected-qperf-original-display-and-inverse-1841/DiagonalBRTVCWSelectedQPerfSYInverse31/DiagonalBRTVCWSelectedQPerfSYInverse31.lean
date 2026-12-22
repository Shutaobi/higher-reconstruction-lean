import HigherReconstruction.DiagonalBRTVCWSelectedQPerfSYDisplayed31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedSYNativeInverse31
open CategoryTheory BoundedCoh StalkBounded
open DiagonalTower (Chain)
open DiagonalClasses (H cls onH)
open BoundedSingularHom (cochain thetaCycle CW73FirstDerivedHomInvariant31)
open BoundedSingularPre (preFullChain nativeSYFixedHomH31 nativeSYFixedHomH31_map nativeSYFixedHomH_afterAc31
  nativeSYFixedHomH_afterAc_inverts31 nativeSYFixedHomH_afterPerf31 nativeSYFixedHomH_inverts_quasi31)
open BoundedQuotient (selectedNativeCone31_perfect_actual selectedCommonPerfIso31 selectedCommonPerfIso31_hom)
open SelectedFirstLocalization (selectedArrow selectedAc)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

variable [IsLocalRing R] {I : Type u} [Fintype I] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "A₀" => object (s.cokernel (point hb))
local notation "B₀" => object (Coh.residue R)

/-! Apply the actual quotient-sourced module inverse to the literal
identity. Explicit LinearMap.toFun keeps elaboration at the certified
fixed-target H⁰ carrier; it does not fold through the dg construction. -/

private theorem selected_module_inverse_from_maps31 {X Y : Type u}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (e : ModuleCat.of k X ≅ ModuleCat.of k Y) (l : X →ₗ[k] Y)
    (x : X) (y : Y) (hm : e.hom.hom = l) (ha : l.toFun x = y) :
    e.inv.hom.toFun y = x := by
  have h : e.hom.hom.toFun x = y := (LinearMap.congr_fun hm x).trans ha
  exact (congrArg (fun z : Y => e.inv.hom.toFun z) h.symm).trans (ModuleCat.inv_hom_apply e x)

theorem selectedSYQPerfDisplayed_hom_linear31
    (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    (selectedSYQPerfDisplayedIso31 k s h hb hCW hF).hom.hom =
      selectedSYActualPre31 k s h hb :=
  congrArg (fun z : ModuleCat.of k (H (cochain k B₀ A₀) 0) ⟶
    ModuleCat.of k (H (cochain k A₀ A₀) 0) => ModuleCat.Hom.hom z)
    (selectedSYQPerfDisplayed_hom31 k s h hb hCW hF)

theorem selectedSYActualPre_inverse_on_identity31
    (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    (selectedSYActualPre31 k s h hb).toFun (selectedSYRightInverse31 k s h hb hCW hF) =
      selectedSYIdentityClass31 k s hb :=
  (selectedSYTwoSidedHZero_actual31 k s h hb hCW hF).1

theorem selectedQPerf_nativeSY_inverse_on_identity31
    (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    @Eq (H (cochain k B₀ A₀) 0)
      ((selectedSYQPerfInvLinear31 k s h hb hCW hF).toFun (selectedSYIdentityClass31 k s hb))
      (selectedSYRightInverse31 k s h hb hCW hF) :=
  selected_module_inverse_from_maps31 k
    (X:=H (cochain k B₀ A₀) 0) (Y:=H (cochain k A₀ A₀) 0)
    (selectedSYQPerfDisplayedIso31 k s h hb hCW hF) (selectedSYActualPre31 k s h hb)
    (selectedSYRightInverse31 k s h hb hCW hF) (selectedSYIdentityClass31 k s hb)
    (selectedSYQPerfDisplayed_hom_linear31 k s h hb hCW hF)
    (selectedSYActualPre_inverse_on_identity31 k s h hb hCW hF)

#print axioms selectedSYQPerfDisplayed_hom_linear31
#print axioms selectedSYActualPre_inverse_on_identity31
#print axioms selectedQPerf_nativeSY_inverse_on_identity31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedSYNativeInverse31
end
