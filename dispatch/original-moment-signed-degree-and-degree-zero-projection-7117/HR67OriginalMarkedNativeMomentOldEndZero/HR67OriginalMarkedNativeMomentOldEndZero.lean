import HigherReconstruction.HR67GZOriginalMomentSignedDegree
import HigherReconstruction.HR67OriginalMarkedCanonicalFullPathEndRead

/-! The supplied α is on H⁰, not on the degree −1 of μ. Its only
read here is the actual degree-zero projection (which is zero).
The same canonical full-array Raw read gives exactly this value. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg
open scoped Classical

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
namespace OriginalSingleCurveHZeroInput
variable {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D)
attribute [local instance] originalFullPathRingInst originalFullPathAlgebraInst

theorem originalMoment_oldEnd_zero_read :
    letI := P.fin
    P.α ((boundariesZero P.E).mkQ
      (degreeProjection 0 (originalUncutMoment (k:=k) P.q Finset.univ))) = 0 := by
  letI := P.fin
  rw [originalUncutMoment_degreeZero_zero P.q, map_zero, map_zero]

theorem originalMoment_sameCanonicalRaw_End_zero :
    letI := residueFinite res
    letI := P.fin
    originalRawFullPathEndHom P.E (canonicalChosenRaw a res P)
      (originalUncutMoment (k:=k) P.q Finset.univ) = 0 := by
  letI := residueFinite res
  letI := P.fin
  rw [canonicalChosenRaw_fullPathEnd_read a res P]
  exact originalMoment_oldEnd_zero_read a res P

#print axioms originalMoment_oldEnd_zero_read
#print axioms originalMoment_sameCanonicalRaw_End_zero
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
