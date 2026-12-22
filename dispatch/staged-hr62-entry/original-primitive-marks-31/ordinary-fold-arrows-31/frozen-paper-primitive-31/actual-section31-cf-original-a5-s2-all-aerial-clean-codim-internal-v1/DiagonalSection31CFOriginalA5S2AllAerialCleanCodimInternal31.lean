import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointRetainedCoordinates31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCodimPhase31

/-! On the frozen clean all-aerial S₂ branch, every actual graph
arc is retained inside the cluster. The direct and reflected
native two-label factors both use the unscaled inner chart.
Consequently the original ambient phase for these arcs is
independent of the normal coordinate, not just so at its limit. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

include h hAll in
theorem cf31A5AllAerialCleanCodimTarget_inside31 (e : ↥G.arcs) :
    cf31A5AllAerialCollarClusterLabel31 F (cf31A5CodimTargetLabel31 e) := by
  have hs : e.val.1 ∈ F.aerials := by
    rw [hAll]
    exact Finset.mem_univ _
  have ht : inside F.aerials F.grounds e.val.2 := by
    by_contra hn
    exact h.2.1 e ⟨hs,hn⟩
  cases hE : e.val.2 with
  | inl i =>
    unfold cf31A5CodimTargetLabel31
    rw [hE]
    exact True.intro
  | inr j =>
    unfold cf31A5CodimTargetLabel31
    rw [hE]
    rw [hE] at ht
    exact ht

include h hAll in
theorem cf31A5AllAerialCleanCodimPairs_inside31 (e : ↥G.arcs) :
    let P := cf31ARRTWPairSubset31 (cf31A5CodimDirectPair31 e)
    let Q := cf31ARRTWPairSubset31 (cf31A5CodimReflectedPair31 e)
    (∀ i ∈ P.val, cf31A5AllAerialCollarClusterLabel31 F i) ∧
      (∀ i ∈ Q.val, cf31A5AllAerialCollarClusterLabel31 F i) := by
  intro P Q
  have ht := cf31A5AllAerialCleanCodimTarget_inside31 F h hAll e
  constructor
  · intro i hi
    change i ∈ ({.inl e.val.1,cf31A5CodimTargetLabel31 e} : Finset (CFDoubleLabels31 b m)) at hi
    rcases Finset.mem_insert.mp hi with eq | hm
    · subst i
      trivial
    · exact (Finset.mem_singleton.mp hm).symm ▸ ht
  · intro i hi
    change i ∈ ({.inr (.inl e.val.1),cf31A5CodimTargetLabel31 e} : Finset (CFDoubleLabels31 b m)) at hi
    rcases Finset.mem_insert.mp hi with eq | hm
    · subst i
      trivial
    · exact (Finset.mem_singleton.mp hm).symm ▸ ht

theorem cf31A5AllAerialInternalJointRetained_normalIndep31
    (S : CF31ARRTWRetainedSubset31 b m) (hs : ∀ i ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F i)
    (z : CF31A5InnerAmbient31 F) (r s : ℝ) (i : ↥S.val) :
    cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll S (z,r) i =
      cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll S (z,s) i := by
  simp only [cf31A5AllAerialJointRetainedCoordinates31,dif_pos hs]

#print axioms cf31A5AllAerialCleanCodimTarget_inside31
#print axioms cf31A5AllAerialCleanCodimPairs_inside31
#print axioms cf31A5AllAerialInternalJointRetained_normalIndep31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
