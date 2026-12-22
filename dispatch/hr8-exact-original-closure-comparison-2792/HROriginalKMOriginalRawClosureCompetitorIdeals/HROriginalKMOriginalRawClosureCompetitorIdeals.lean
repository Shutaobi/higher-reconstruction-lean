import HROriginalKMOriginalRawClosureCandidate

/-! The actual dense factor in any competing chart determines the
literal closure ideal whenever its ring read is injective. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawClosureCompetitorIso

open AlgebraicGeometry CategoryTheory W4Universal HROriginalKMOriginalRawClosureCandidate
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawAmbientGlue HROriginalKMRawWholeDenseAgreement
open HROriginalKMRawOriginalCoversSix
universe u
variable {K : Type u} [Field K] [CharZero K]

local instance competitorIdealAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance competitorIdealDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

theorem originalRawCandidateIdeal_of_dense_injective
    {Z : Scheme.{u}} {i : Z ⟶ literalOriginalRawAmbient K}
    (C : Candidate K i) (v : NativeOriginalDenseScheme K ⟶ Z)
    (hv : v ≫ i = originalSixDenseLanding K ≫ originalRawGraphToGluedAmbient K)
    (a : OriginalPublishedFrameIndex) (hinj : Function.Injective (originalCandidateChartDenseRead C v hv a)) :
    C.chartIdeal a = RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2) := by
  apply Ideal.ext
  intro x
  let q := Ideal.Quotient.mk (C.chartIdeal a)
  let d := originalCandidateChartDenseRead C v hv a
  have h : d (q x) = wholeRawSameSideBaseDense K a.1 a.2 x :=
    DFunLike.congr_fun (originalCandidateChartDenseRead_factor C v hv a) x
  change x ∈ C.chartIdeal a ↔ wholeRawSameSideBaseDense K a.1 a.2 x = 0
  rw [← h]
  constructor
  · intro hx
    have hq : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [hq, map_zero]
  · intro hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact hinj (hx.trans (map_zero d).symm)

#print axioms originalRawCandidateIdeal_of_dense_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawClosureCompetitorIso
