import HigherReconstruction.DiagonalBRTVCWOmegaActualThetaDoubleLocalization31
import HigherReconstruction.DiagonalBRTVCWSelectedQPerfSYInverse31

/-! The actual qPerf→full SY H⁰ functor sends the original selected
inverse to the previously verified same native [p ε i] class.
This is a same-arrow naturality result in the genuine H⁰ category,
not a statement about an arbitrary target projection. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh StalkBounded
open DiagonalTower (Chain)
open DiagonalClasses (H)
open BoundedSingularHom (cochain CW73FirstDerivedHomInvariant31)
open BoundedQuotient (selectedNativeCone31_perfect_actual selectedCommonPerfIso31 selectedCommonPerfIso31_hom)
open SelectedFirstLocalization (selectedArrow selectedAc)
open SelectedSYNativeInverse31 (selectedSYRightInverse31 selectedSYTwoSidedHZero_actual31)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable {I : Type u} [Fintype I] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

local notation "A₀" => object (s.cokernel (point hb))
local notation "B₀" => object (Coh.residue R)

theorem selectedActualThetaPerf_hom31 (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    let G := nativeThetaHZeroAfterPerf31 k hCW
    let E := selectedCommonPerfIso31 k s h hb (selectedNativeCone31_perfect_actual k s h hb hF)
    @Eq (H (cochain k A₀ B₀) 0) (G.map E.hom)
      (boundedThetaHZero31 k (show Chain A₀.cochain B₀.cochain from selectedArrow s h hb)) := by
  let E := selectedCommonPerfIso31 k s h hb (selectedNativeCone31_perfect_actual k s h hb hF)
  change (nativeThetaHZeroAfterPerf31 k hCW).map E.hom = _
  rw [selectedCommonPerfIso31_hom]
  exact nativeThetaHZero_afterPerf_map31 k hCW (selectedArrow s h hb)

theorem selectedActualThetaPerf_inv31 (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    let G := nativeThetaHZeroAfterPerf31 k hCW
    let E := selectedCommonPerfIso31 k s h hb (selectedNativeCone31_perfect_actual k s h hb hF)
    @Eq (H (cochain k B₀ A₀) 0) (G.map E.inv) (selectedSYRightInverse31 k s h hb hCW hF) := by
  let G := nativeThetaHZeroAfterPerf31 k hCW
  let E := selectedCommonPerfIso31 k s h hb (selectedNativeCone31_perfect_actual k s h hb hF)
  let U := G.mapIso E
  let a : (ActualSYHZeroObj31.mk B₀ : ActualSYHZeroObj31 k R) ⟶ ActualSYHZeroObj31.mk A₀ :=
    selectedSYRightInverse31 k s h hb hCW hF
  have hh : U.hom ≫ a = 𝟙 _ := by
    change boundedCupHZero31 k (G.map E.hom) (selectedSYRightInverse31 k s h hb hCW hF) =
      boundedThetaHZero31 k (Chain.id A₀.cochain)
    rw [selectedActualThetaPerf_hom31 k s h hb hCW hF,boundedCupHZero_preTheta31]
    exact (selectedSYTwoSidedHZero_actual31 k s h hb hCW hF).1
  change U.inv = a
  calc
    _ = U.inv ≫ 𝟙 _ := (Category.comp_id U.inv).symm
    _ = U.inv ≫ (U.hom ≫ a) := congrArg (fun f => U.inv ≫ f) hh.symm
    _ = _ := by rw [← Category.assoc,U.inv_hom_id,Category.id_comp]

#print axioms selectedActualThetaPerf_hom31
#print axioms selectedActualThetaPerf_inv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
