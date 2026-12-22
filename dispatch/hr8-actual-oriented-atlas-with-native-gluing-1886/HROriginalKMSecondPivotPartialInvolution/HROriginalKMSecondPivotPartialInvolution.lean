import D5GeoKMOriginalResidualAmbientTriple

/-!
On the original larger ambient overlap the partial graph switch is an
involution on the whole localization whenever every changed slot is
actually inverted. This includes, but does not identify with, the
minimal pair overlap.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMPartialInvolution

open W4Universal
universe u
variable (K : Type u) [Field K]

theorem originalPartialSwitch_involution (J L : Finset (Fin 4)) (h : L ⊆ J) :
    (partialAmbientSwitch K J L).comp (partialAmbientSwitch K J L) =
      RingHom.id (AmbientOverlap K J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change partialAmbientSwitch K J L
      (partialAmbientSwitch K J L (ambientOpen K J (MvPolynomial.C a))) =
      ambientOpen K J (MvPolynomial.C a)
    rw [partialAmbientSwitch_C, partialAmbientSwitch_C]
  · intro j
    change partialAmbientSwitch K J L
      (partialAmbientSwitch K J L (ratioCoordinate K J j)) = ratioCoordinate K J j
    by_cases hj : j ∈ L
    · rw [partialAmbientSwitch_ratio, partiallySwitchedCoordinate, if_pos hj,
        partialAmbientSwitch_inverse K J L j (h hj), if_pos hj]
    · rw [partialAmbientSwitch_ratio, partiallySwitchedCoordinate, if_neg hj,
        partialAmbientSwitch_ratio, partiallySwitchedCoordinate, if_neg hj]

theorem originalPartialSwitch_involution_apply (J L : Finset (Fin 4)) (h : L ⊆ J)
    (a : AmbientOverlap K J) :
    partialAmbientSwitch K J L (partialAmbientSwitch K J L a) = a :=
  DFunLike.congr_fun (originalPartialSwitch_involution K J L h) a

#print axioms originalPartialSwitch_involution
#print axioms originalPartialSwitch_involution_apply

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMPartialInvolution
