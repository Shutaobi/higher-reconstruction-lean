import HigherReconstruction.DiagonalBRTVActualNativePrintedPRetHZeroRead31
import HigherReconstruction.DiagonalBRTVActualNativePrintedAlphaHZeroIso31

/-! The actual native p_W, namely the inverse of the same qα
followed by the same qP_R. Its zero-word factor is only qP_R. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian MvPowerSeries BoundedCoh BoundedQuotient StalkBounded
open Axis.MatrixBar.FirstJet Source.Raw
universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable {I : Type u} [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
attribute [local irreducible] Source.presentation
local notation "Kₚ" => nativePerfectK31 R
local notation "P₀" => rawFrozenPrintedPartCoh31 e
local notation "C₀" => rawFrozenPrintedWholeCoh31 e
local notation "κ₀" => Coh.residue R
local notation "Q" => wordHZeroChainFunctor31 k (Kₚ)

def actualNativePrintedP0RetFromResidue31 (hF : A.normalized.potential ≠ 0) :
    (⟨object (κ₀)⟩ : WordHZeroObj31 k (Kₚ)) ⟶ ⟨object (P₀)⟩ :=
  letI : IsIso (actualNativePrintedAlphaHZero31 k e) :=
    actualNativePrintedAlphaHZero_isIso31 k e hF
  CategoryTheory.inv (actualNativePrintedAlphaHZero31 k e) ≫ actualNativePrintedPRetHZero31 k e

theorem actualNativePrintedP0RetFromResidue_comp31 (hF : A.normalized.potential ≠ 0) :
    actualNativePrintedAlphaHZero31 k e ≫ actualNativePrintedP0RetFromResidue31 k e hF =
      actualNativePrintedPRetHZero31 k e := by
  letI : IsIso (actualNativePrintedAlphaHZero31 k e) :=
    actualNativePrintedAlphaHZero_isIso31 k e hF
  change actualNativePrintedAlphaHZero31 k e ≫
    (CategoryTheory.inv (actualNativePrintedAlphaHZero31 k e) ≫ actualNativePrintedPRetHZero31 k e) =
      actualNativePrintedPRetHZero31 k e
  rw [IsIso.hom_inv_id_assoc]

#print axioms actualNativePrintedP0RetFromResidue31
#print axioms actualNativePrintedP0RetFromResidue_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
