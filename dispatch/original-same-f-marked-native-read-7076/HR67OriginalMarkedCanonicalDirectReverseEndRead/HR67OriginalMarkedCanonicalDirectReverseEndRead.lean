import HigherReconstruction.HR67OriginalMarkedCanonicalFullPathEndRead
import HigherReconstruction.HR67GZOriginalNativeGeneratorSignedDegrees
import HigherReconstruction.HR67GZOriginalLengthOneVertex

/-! The chosen pre-deletion F reads the literal old ordinary arrow in
α, and kills its native degree −1 reverse atom in the same End. It does
not say that the reverse atom vanishes in the source or choose η. -/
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

theorem canonicalChosenRaw_fullPathEnd_direct_read (j : P.J) :
    letI := residueFinite res
    originalRawFullPathEndHom P.E (canonicalChosenRaw a res P)
        (chart.values (nativeOriginalLengthOne (k:=k) P.q j)) =
      P.α ((boundariesZero P.E).mkQ
        (degreeProjection 0 (PCDual.GZ.Literal.single (q:=P.q) (P.q.src j) [original j]))) := by
  letI := residueFinite res
  rw [canonicalChosenRaw_fullPathEnd_read a res P, nativeOriginalLengthOne_coeffs]

theorem canonicalChosenRaw_fullPathEnd_reverse_zero (j : P.J) :
    letI := residueFinite res
    originalRawFullPathEndHom P.E (canonicalChosenRaw a res P)
      (PCDual.GZ.Literal.atom (k:=k) (q:=PCDual.GZ.gamma P.q) (P.q.dst j) [reverse j]) = 0 := by
  letI := residueFinite res
  let x : (PCDual.GZ.gamma P.q).Path → k :=
    PCDual.GZ.Literal.atom (k:=k) (q:=PCDual.GZ.gamma P.q) (P.q.dst j) [reverse j]
  have hx : PCDual.GZ.Literal.homogeneous (-1) x :=
    (originalNativeSingleton_atoms_homogeneous (k:=k) P.q j (P.q.dst j)).2.1
  have hz : degreeProjection 0 x = (0 : ZeroArray k (PCDual.GZ.gamma P.q)) := by
    funext p
    change x p.val = 0
    apply hx
    rw [p.property]
    decide
  change originalRawFullPathEndHom P.E (canonicalChosenRaw a res P) x = 0
  rw [canonicalChosenRaw_fullPathEnd_read a res P, hz, map_zero, map_zero]

#print axioms canonicalChosenRaw_fullPathEnd_direct_read
#print axioms canonicalChosenRaw_fullPathEnd_reverse_zero
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
