import HigherReconstruction.DiagonalBRTVSYStalkQAcHZeroReader
import HigherReconstruction.DiagonalBRTVSYStalkFoldPV

/-! The same selected arrow in one genuine Yoneda colimit H^0 window:
read it through ordinary H^0 of qAc, and use the actual arity-zero
ingress. This identifies the resulting class with the FoldPV class.
It is only a fixed-arrow readback, not a comparison of the two dg
categories, a Verdier factorization, or a proof of Corollary 7.5. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedQAcFoldWindow
open CategoryTheory
open DiagonalClasses (cls)
open BoundedCoh (qAc)
open StalkBounded (object)
open FirstCohomology (hZeroDerived stalkHZeroEquiv selectedAc_theta_read)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone

universe u
variable {R : Type u} [CommRing R]

/-- Read an arrow between the images of the two original stalks using
the canonical ordinary H^0 identifications x ↦ [x]. -/
def readStalkArrow {M N : Coh R}
    (a : (qAc R).obj (object M) ⟶ (qAc R).obj (object N)) : M.M →ₗ[R] N.M :=
  (stalkHZeroEquiv N).symm.toLinearMap.comp
    (((hZeroDerived R).map a).hom.comp (stalkHZeroEquiv M).toLinearMap)

variable {k I : Type u} [Field k] [Algebra k R] [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

local notation "C₀" => s.cokernel (point hb)
local notation "K₀" => Coh.residue R

theorem selectedAc_read_eq :
    readStalkArrow (M:=C₀) (N:=K₀) (SelectedFirstLocalization.selectedAc s h hb) =
      s.comparison h hb := by
  apply LinearMap.ext
  intro x
  exact selectedAc_theta_read s h hb x

/-- Both sides land in the same actual degree-zero kernel/image quotient,
with the same two chosen stalks. -/
theorem selectedAc_read_same_foldPV :
    GenericLimitHZero.classOf k C₀ K₀
        (readStalkArrow (M:=C₀) (N:=K₀) (SelectedFirstLocalization.selectedAc s h hb)) =
      cls (GenericLimitHZero.cochainWindow k C₀ K₀) 0 (FoldPV.foldedCycle s h hb) := by
  rw [selectedAc_read_eq]
  exact (GenericLimitHZero.selectedAugmentation_actual k s h hb).symm.trans
    (FoldPV.folded_theta_hzero s h hb).symm

#print axioms selectedAc_read_eq
#print axioms selectedAc_read_same_foldPV
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedQAcFoldWindow
end
