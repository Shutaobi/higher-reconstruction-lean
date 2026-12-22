import D5GeoKMOriginalResidualCoefficientEquiv
import D5GeoKMPublishedCompletedAmbientFirstReciprocal

/-! The two literal completed first-ratio charts, after inverting an
arbitrary product of marked residual slots. The first reciprocal is
the actual native overlap map and commutes with the four projective
frame changes on these genuine intersections. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange
open RawProjectiveMixedSwitch
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

abbrev PublishedCompletedFirstVResidualOverlap (J : Finset (Fin 4)) := RawProjectiveMixedSwitch.Local (Overlap (actual c i)) J
abbrev PublishedCompletedFirstUResidualOverlap (J : Finset (Fin 4)) := RawProjectiveMixedSwitch.Local (Overlap (actual c i).rev) J

def publishedCompletedFirstResidualReciprocal (J : Finset (Fin 4)) :
    PublishedCompletedFirstVResidualOverlap c i J ≃+* PublishedCompletedFirstUResidualOverlap c i J :=
  residualCoefficientEquiv (actualOverlap c i) J

theorem publishedCompletedFirstResidualReciprocal_raw (J : Finset (Fin 4))
    (a : PublishedCompletedAmbientFirstV c i) :
    publishedCompletedFirstResidualReciprocal c i J (openRead (Overlap (actual c i)) J a) =
      openRead (Overlap (actual c i).rev) J (publishedCompletedAmbientFirstReciprocal c i a) := by
  change residualCoefficientEquiv (actualOverlap c i) J (openRead (Overlap (actual c i)) J a) =
    openRead (Overlap (actual c i).rev) J (MvPolynomial.map (actualOverlap c i).toRingHom a)
  exact residualCoefficientEquiv_raw (actualOverlap c i) J a

theorem publishedCompletedFirstResidualReciprocal_slot (J : Finset (Fin 4)) (j : Fin 4) :
    publishedCompletedFirstResidualReciprocal c i J (coordinate (Overlap (actual c i)) J j) =
      coordinate (Overlap (actual c i).rev) J j := by
  change publishedCompletedFirstResidualReciprocal c i J (openRead (Overlap (actual c i)) J (MvPolynomial.X j)) =
    openRead (Overlap (actual c i).rev) J (MvPolynomial.X j)
  rw [publishedCompletedFirstResidualReciprocal_raw, publishedCompletedAmbientFirstReciprocal_slot]

theorem publishedCompletedFirstResidualReciprocal_base (J : Finset (Fin 4)) (a : Local.BaseRing c) :
    publishedCompletedFirstResidualReciprocal c i J
        (openRead (Overlap (actual c i)) J (MvPolynomial.C (coeff (actual c i) a))) =
      openRead (Overlap (actual c i).rev) J (MvPolynomial.C (coeff (actual c i).rev a)) := by
  rw [publishedCompletedFirstResidualReciprocal_raw, publishedCompletedAmbientFirstReciprocal_base]

theorem publishedCompletedFirstResidualReciprocal_first (J : Finset (Fin 4)) :
    publishedCompletedFirstResidualReciprocal c i J
        (openRead (Overlap (actual c i)) J (MvPolynomial.C (gen (actual c i)))) =
      openRead (Overlap (actual c i).rev) J (MvPolynomial.C (recipGen (actual c i).rev)) := by
  rw [publishedCompletedFirstResidualReciprocal_raw, publishedCompletedAmbientFirstReciprocal_gen]

theorem publishedCompletedFirstResidualReciprocal_switch (J L : Finset (Fin 4)) (hL : L ⊆ J) :
    (publishedCompletedFirstResidualReciprocal c i J).toRingHom.comp
      (partialSwitch (Overlap (actual c i)) J L) =
      (partialSwitch (Overlap (actual c i).rev) J L).comp
        (publishedCompletedFirstResidualReciprocal c i J).toRingHom :=
  residualCoefficientEquiv_same_switch (actualOverlap c i) J L hL

#print axioms publishedCompletedFirstResidualReciprocal_raw
#print axioms publishedCompletedFirstResidualReciprocal_slot
#print axioms publishedCompletedFirstResidualReciprocal_base
#print axioms publishedCompletedFirstResidualReciprocal_first
#print axioms publishedCompletedFirstResidualReciprocal_switch
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
