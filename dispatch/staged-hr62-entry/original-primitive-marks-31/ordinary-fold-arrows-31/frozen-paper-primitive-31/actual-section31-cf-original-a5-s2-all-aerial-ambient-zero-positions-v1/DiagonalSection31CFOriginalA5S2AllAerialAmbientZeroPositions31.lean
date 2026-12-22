import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialFullNormalRecover31

/-! For the actual all-aerial two-ground S₂ collar, zero normal
scale coalesces precisely its true inside labels. The other ground
is still the specified one, at the original signed displacement.
These are pointwise identities on the ambient tangential axis,
with the same labels and affine center, not a description of a
different real face. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

theorem cf31A5AllAerialAmbientRaw_zeroInside31 (x : CF31A5InnerAmbient31 F)
    (i : CFDoubleLabels31 b m) (hi : cf31A5AllAerialCollarClusterLabel31 F i) :
    cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll (x,(0:ℝ)) i =
      (cfRealNearCenter31 F h y,0) := by
  rcases i with i | (i | i)
  · simp only [cf31A5AllAerialAmbientRawDoubled31,cfAffinePoint31,zero_mul,add_zero]
  · simp only [cf31A5AllAerialAmbientRawDoubled31,cfAffinePoint31,zero_mul,add_zero,bar,neg_zero]
  · change i ∈ F.grounds at hi
    simp only [cf31A5AllAerialAmbientRawDoubled31,dif_pos hi,zero_mul,add_zero]

theorem cf31A5AllAerialAmbientRaw_zeroOutside31 (x : CF31A5InnerAmbient31 F)
    (j : {j : Fin m // j ∉ F.grounds}) :
    cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll (x,(0:ℝ)) (.inr (.inr j.val)) =
      (cfRealNearCenter31 F h y + (-1:ℝ)^F.before,0) := by
  have e := cf31A5AllAerialAmbientRawDoubled_outsideGap31 F h ha y hAll j (x,(0:ℝ))
  rw [cf31A5AllAerialAmbientRawDoubled_first31 F h ha y hAll (x,(0:ℝ))] at e
  apply Prod.ext
  · exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)
  · simp only [cf31A5AllAerialAmbientRawDoubled31,dif_neg j.property]

#print axioms cf31A5AllAerialAmbientRaw_zeroInside31
#print axioms cf31A5AllAerialAmbientRaw_zeroOutside31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
