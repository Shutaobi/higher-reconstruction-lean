import HROriginalKMOriginalRawAmbientOverPolynomial
import HROriginalKMRawAllNativeGlue

/-! On each whole actual graph chart the before-wire ambient's
polynomial projection factors through the original contraction,
not merely through an abstract isomorphic affine ring. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOverPolynomial

open W4Universal HROriginalWireBase HROriginalKMRawOriginalBaseOverlap HROriginalKMPrincipalRingScheme
open HROriginalKMRawAllNativeGlue HROriginalKMRawGraphPrincipalOpens
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance rawGraphBaseBeforeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawGraphBaseDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance rawGraphBaseCutRing (s : Bool) (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

theorem originalRawGraphChart_over_polynomial (s : Bool) (f : Fin 4 → Bool) :
    originalRawFrameClosureInclusion K s f ≫ originalRawAmbientChartToPolynomial K =
      exactSpecMap (originalWholeRawGraphSurfaceRead K s f) ≫ originalWireSurfaceToPolynomial K := by
  let q := ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f)
  have h : q.comp (originalRawAmbientBaseRead K) = (originalWholeRawGraphSurfaceRead K s f).comp
      (Ideal.Quotient.mk (EquationIdeal K)) := by
    apply RingHom.ext
    intro x
    change q (MvPolynomial.C (rawInAmbient K x)) =
      originalWholeRawGraphSurfaceRead K s f (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) x)
    simp only [originalWholeRawGraphSurfaceRead, HROriginalWireBase.readSurface, Ideal.Quotient.lift_mk,
      originalWholeRawGraphSurfaceCoeff, RingHom.comp_apply, q]
  change exactSpecMap q ≫ exactSpecMap (originalRawAmbientBaseRead K) =
    exactSpecMap (originalWholeRawGraphSurfaceRead K s f) ≫ exactSpecMap (Ideal.Quotient.mk (EquationIdeal K))
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

#print axioms originalRawGraphChart_over_polynomial
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOverPolynomial
