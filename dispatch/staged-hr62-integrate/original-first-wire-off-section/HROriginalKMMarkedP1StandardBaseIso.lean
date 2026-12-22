import HROriginalKMMarkedP1StandardCartesian

/-! The completed/pulled relative line is precisely the standard
relative projective line on the new ring, with both old projective-leg
and new structural-base projections unchanged. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
universe u
variable {R B : Type u} [CommRing R] [CommRing B] (s : R →+* B)

def markedP1PulledToStandard : markedP1Pulled s ⟶ markedP1 B :=
  (lineStandardBaseChange_isPullback s).lift (markedP1PulledToOld s) (markedP1PulledToBase s)
    (markedP1Pullback_isPullback s).w

def markedP1StandardToPulled : markedP1 B ⟶ markedP1Pulled s :=
  (markedP1Pullback_isPullback s).lift (lineStandardBaseChangeMap s) (lineToBase B)
    (lineStandardBaseChange_isPullback s).w

theorem markedP1PulledToStandard_old :
    markedP1PulledToStandard s ≫ lineStandardBaseChangeMap s = markedP1PulledToOld s :=
  (lineStandardBaseChange_isPullback s).lift_fst _ _ _

theorem markedP1PulledToStandard_base :
    markedP1PulledToStandard s ≫ lineToBase B = markedP1PulledToBase s :=
  (lineStandardBaseChange_isPullback s).lift_snd _ _ _

theorem markedP1StandardToPulled_old :
    markedP1StandardToPulled s ≫ markedP1PulledToOld s = lineStandardBaseChangeMap s :=
  (markedP1Pullback_isPullback s).lift_fst _ _ _

theorem markedP1StandardToPulled_base :
    markedP1StandardToPulled s ≫ markedP1PulledToBase s = lineToBase B :=
  (markedP1Pullback_isPullback s).lift_snd _ _ _

def markedP1PulledStandardIso : markedP1Pulled s ≅ markedP1 B where
  hom := markedP1PulledToStandard s
  inv := markedP1StandardToPulled s
  hom_inv_id := by
    apply (markedP1Pullback_isPullback s).hom_ext
    · simp only [Category.assoc, markedP1StandardToPulled_old, markedP1PulledToStandard_old, Category.id_comp]
    · simp only [Category.assoc, markedP1StandardToPulled_base, markedP1PulledToStandard_base, Category.id_comp]
  inv_hom_id := by
    apply (lineStandardBaseChange_isPullback s).hom_ext
    · simp only [Category.assoc, markedP1PulledToStandard_old, markedP1StandardToPulled_old, Category.id_comp]
    · simp only [Category.assoc, markedP1PulledToStandard_base, markedP1StandardToPulled_base, Category.id_comp]

#print axioms markedP1PulledToStandard_old
#print axioms markedP1PulledToStandard_base
#print axioms markedP1PulledStandardIso
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
