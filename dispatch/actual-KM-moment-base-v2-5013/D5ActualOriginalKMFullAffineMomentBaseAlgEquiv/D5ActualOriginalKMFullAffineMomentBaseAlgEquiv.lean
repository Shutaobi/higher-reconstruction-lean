import D5ActualOriginalKMFullAffineMomentBaseEquiv

/-! The full affine parameter comparison respects the very same
ground field map, hence is a Cartan algebra identification rather
than merely an unlabelled ring isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalKMFullAffineMomentBaseEquiv_ground (a : K) :
    originalKMFullAffineMomentBaseEquiv K (actualCBHTraceClass K (MvPolynomial.C a)) =
      MvPolynomial.C a := by
  change originalKMFiniteMomentForward K (actualCBHTraceEliminate K (actualCBHTraceClass K (MvPolynomial.C a))) = _
  rw [actualCBHTraceEliminate_class, actualCBHTraceSimplification_C]
  exact MvPolynomial.eval₂Hom_C _ _ _

def originalKMFullAffineMomentBaseAlgEquiv : ActualCBHAffineTraceBase K ≃ₐ[K] OriginalParameters K :=
  AlgEquiv.ofRingEquiv (f := originalKMFullAffineMomentBaseEquiv K)
    (fun a => originalKMFullAffineMomentBaseEquiv_ground K a)

theorem originalKMFullAffineMomentBaseAlgEquiv_reads (v : Option (Fin 5)) :
    originalKMFullAffineMomentBaseAlgEquiv K (actualCBHTraceClass K (MvPolynomial.X v)) =
      originalKMExtendedMoment K v :=
  originalKMFullAffineMomentBaseEquiv_reads K v

#print axioms originalKMFullAffineMomentBaseEquiv_ground
#print axioms originalKMFullAffineMomentBaseAlgEquiv_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
