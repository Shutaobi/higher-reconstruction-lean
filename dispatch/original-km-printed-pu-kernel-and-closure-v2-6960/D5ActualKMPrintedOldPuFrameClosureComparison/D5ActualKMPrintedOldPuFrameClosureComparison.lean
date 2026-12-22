import D5ActualKMPrintedOldPuFrameKernel

/-! The printed kernel quotient on the full Pu ambient is the same
closed subscheme chart as the original native localized graph; the
isomorphism reads the original ambient ring, not only the abstract
quotient ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalKMPrintedPuClosureAmbientRing : CommRing (FirstUSixthWholeAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := firstUProductOriginalPu K)

abbrev OriginalKMPrintedPuFrameClosure (flip : Fin 4 → Bool) :=
  FirstUSixthWholeAmbient K ⧸ RingHom.ker (originalKMPrintedPuFrameRead K flip)

def originalKMPrintedPuFrameClosureEquiv (flip : Fin 4 → Bool) :
    OriginalKMPrintedPuFrameClosure K flip ≃+* SixthActualAlternateLocalization K flip :=
  (Ideal.quotEquivOfEq
    (congrArg RingHom.ker (originalKMPrintedPuFrameRead_native K flip))).trans
    (firstURawOnPuClosureEquiv K flip)

theorem originalKMPrintedPuFrameClosureEquiv_ambient (flip : Fin 4 → Bool)
    (a : FirstUSixthWholeAmbient K) :
    originalKMPrintedPuFrameClosureEquiv K flip
      (Ideal.Quotient.mk (RingHom.ker (originalKMPrintedPuFrameRead K flip)) a) =
      firstURawOnPuLocalizedRead K flip a := by
  rw [originalKMPrintedPuFrameClosureEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    firstURawOnPuClosure_ambient]

#print axioms originalKMPrintedPuFrameClosureEquiv
#print axioms originalKMPrintedPuFrameClosureEquiv_ambient
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
