import D5ActualKMPrintedOldPuClearedReads
import D5GeoKMUniversalOriginalRawUFrameOnPuCut

/-! Compare whole polynomial evaluators in the actual raw Pu ambient,
in all sixteen original residual frames. The last kernel equality
uses schematic density of the real V overlap, not closed point
equality; the source is the full original Pu chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalKMPrintedPuAmbientRing : CommRing (FirstUSixthWholeAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := firstUProductOriginalPu K)

theorem originalKMPrintedPu_overlap_unit (j : Fin 4) :
    IsUnit (oldUPrincipalVRead K (originalKMPrintedPuRatio K j)) := by
  rw [originalKMPrintedPu_ratio_native]
  exact sixthActualDense_ratio_isUnit K j

def originalKMPrintedPuFrameVar (flip : Fin 4 → Bool) (j : Fin 4) :
    OldUPrincipalV K :=
  if flip j = true then ↑(originalKMPrintedPu_overlap_unit K j).unit⁻¹
  else oldUPrincipalVRead K (originalKMPrintedPuRatio K j)

theorem originalKMPrintedPuFrameVar_native (flip : Fin 4 → Bool) (j : Fin 4) :
    originalKMPrintedPuFrameVar K flip j = sixthActualAlternateDenseVar K flip j := by
  by_cases hj : flip j = true
  · rw [originalKMPrintedPuFrameVar, sixthActualAlternateDenseVar, if_pos hj, if_pos hj]
    have h : (originalKMPrintedPu_overlap_unit K j).unit =
        (sixthActualDense_ratio_isUnit K j).unit := by
      apply Units.ext
      exact (originalKMPrintedPu_overlap_unit K j).unit_spec.trans
        ((congrArg (oldUPrincipalVRead K) (originalKMPrintedPu_ratio_native K j)).trans
          (sixthActualDense_ratio_isUnit K j).unit_spec.symm)
    exact congrArg (fun u : (OldUPrincipalV K)ˣ => (↑u⁻¹ : OldUPrincipalV K)) h
  · rw [originalKMPrintedPuFrameVar, sixthActualAlternateDenseVar, if_neg hj, if_neg hj,
      originalKMPrintedPu_ratio_native]

def originalKMPrintedPuFrameRead (flip : Fin 4 → Bool) : FirstUSixthWholeAmbient K →+* OldUPrincipalV K :=
  (MvPolynomial.eval₂Hom (oldUPrincipalVRead K) (originalKMPrintedPuFrameVar K flip)).comp
    (firstURawOnPuAmbientMap K)

theorem originalKMPrintedPuFrameRead_native (flip : Fin 4 → Bool) :
    originalKMPrintedPuFrameRead K flip = firstURawOnPuDenseRead K flip := by
  have h : originalKMPrintedPuFrameVar K flip = sixthActualAlternateDenseVar K flip :=
    funext (originalKMPrintedPuFrameVar_native K flip)
  rw [originalKMPrintedPuFrameRead, firstURawOnPuDenseRead, sixthActualAlternateDenseRead, h]

theorem originalKMPrintedPuFrameGraph_kernel (flip : Fin 4 → Bool) :
    RingHom.ker (originalKMPrintedPuFrameRead K flip) = RingHom.ker (firstURawOnPuLocalizedRead K flip) :=
  (congrArg RingHom.ker (originalKMPrintedPuFrameRead_native K flip)).trans
    (firstURawOnPu_same_ambient_kernel K flip)

#print axioms originalKMPrintedPuFrameRead_native
#print axioms originalKMPrintedPuFrameGraph_kernel
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
