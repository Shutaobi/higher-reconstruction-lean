import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedInverseImage31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedFunctorMarks31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedAlphaInc31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaAdjointMarkedSquare31

/-! A selected marked square in the single original literal MF category.
For the actual ordinary inverse of Σ, the projection of α∘i is the
original literal i after the two specified marking isomorphisms. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000
variable [IsLocalRing R]
local notation "Lₚ" => (frozenPrintedPartLabel31 A)
local notation "Lₖ" => (frozenPrintedWholeLabel31 A)
local notation "Eₚ" => (canonicalSigmaPrintedPartEntry31 e)
local notation "Eₖ" => (canonicalSigmaPrintedWholeEntry31 e)
local notation "Qϟ" => (canonicalSigmaPrintedReference31 k R)
local notation "Tₘ" => (canonicalSigmaPrintedInputTable31 A)
local notation "Cₘ" => (Table.OriginalHZeroObj31 (Tₘ))
local notation "Cϟ" => (canonicalSigmaPrintedHZeroTarget31 k R)
local notation "qϟ" => (canonicalSigmaPrintedProjection31 k R)

variable (nz : A.potential ≠ 0)
variable [(canonicalSigmaPrintedFunctor31 e nz).IsEquivalence]


theorem canonicalSigmaPrintedIncInverseImageSquare31 :
    canonicalSigmaPrintedIncClass31 A ≫ (canonicalSigmaPrintedPointInverseImageIso31 e nz).hom =
      (canonicalSigmaPrintedPartInverseImageIso31 e nz).hom ≫
        (canonicalSigmaPrintedEquivalence31 e nz).inverse.map (canonicalPrintedP0IntoResidue31 e nz) := by
  let E := canonicalSigmaPrintedEquivalence31 e nz
  let α := canonicalSigmaPrintedPartImageIso31 e nz
  let β := canonicalSigmaPrintedPointImageIso31 e nz
  let i := canonicalSigmaPrintedIncClass31 A
  let j := canonicalPrintedP0IntoResidue31 e nz
  have hi : E.functor.map i = canonicalSigmaPrintedInc31 e nz :=
    canonicalSigmaPrintedFunctor_inc31 e nz
  have hj : (α.inv ≫ E.functor.map i) ≫ β.hom = j := by
    rw [hi]
    exact canonicalSigmaPrintedAlphaInc31 e nz
  apply canonicalSigmaAdjointMarkedSquare31 E α β i j
  calc
    _ = (α.hom ≫ α.inv) ≫ (E.functor.map i ≫ β.hom) := by
      rw [α.hom_inv_id, Category.id_comp]
    _ = α.hom ≫ ((α.inv ≫ E.functor.map i) ≫ β.hom) := by simp only [Category.assoc]
    _ = _ := congrArg (fun x => α.hom ≫ x) hj

#print axioms canonicalSigmaPrintedIncInverseImageSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
