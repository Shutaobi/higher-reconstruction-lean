import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialVariableOuterInsertion31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedGraftFactor31

/-! At the actual variable-outer S₂ zero face, the only repeated
positions are at the merged cluster. Thus every retained subset
that is not wholly internal has positive moment already at zero.
This includes genuinely all-exterior retained subsets. No uniqueness
of the outside ground, choice of affine gauge, or Clean is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)

private theorem cf31A5OriginalVariableOuterMark_neOutside31
    (j : {j : Fin m // j ∉ F.grounds}) :
    cfRealExactGroundMark31 F ≠ cfRealExactGroundOutside31 F j := by
  intro h
  have e := congrArg Fin.val h
  exact (cfRealExactGroundOutside_rank31 F j).1 (e.symm.trans (cfRealExactGroundMark_rank31 F))

private theorem cf31A5OriginalVariableOuterOutside_injective31 :
    Function.Injective (cfRealExactGroundOutside31 F) := by
  intro i j h
  have e := congrArg (fun k => (cfRealFaceOuterGroundEquiv31 F) k) h
  change (cfRealFaceOuterGroundEquiv31 F) ((cfRealFaceOuterGroundEquiv31 F).symm (some i)) =
    (cfRealFaceOuterGroundEquiv31 F) ((cfRealFaceOuterGroundEquiv31 F).symm (some j)) at e
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at e
  exact Option.some.inj e

private theorem cf31A5OriginalVariableOuterCluster_rank31
    (i : CFDoubleLabels31 b m) (hi : cf31A5AllAerialCollarClusterLabel31 F i) :
    cf31A5OriginalDoubledQuotientRank31 F i = cfRealExactGroundMark31 F := by
  rcases i with i | (i | i)
  · rfl
  · rfl
  · change i ∈ F.grounds at hi
    simp only [cf31A5OriginalDoubledQuotientRank31,dif_pos hi]

private theorem cf31A5OriginalVariableOuterNoncluster_label31
    (i : CFDoubleLabels31 b m) (hi : ¬ cf31A5AllAerialCollarClusterLabel31 F i) :
    ∃ j : {j : Fin m // j ∉ F.grounds}, i = .inr (.inr j.val) := by
  rcases i with i | (i | i)
  · exact (hi trivial).elim
  · exact (hi trivial).elim
  · exact ⟨⟨i,hi⟩,rfl⟩

theorem cf31A5OriginalVariableOuterQuotientRank_ne31
    (i j : CFDoubleLabels31 b m)
    (hi : ¬ cf31A5AllAerialCollarClusterLabel31 F i) (hij : i ≠ j) :
    cf31A5OriginalDoubledQuotientRank31 F i ≠ cf31A5OriginalDoubledQuotientRank31 F j := by
  obtain ⟨a,ha⟩ := cf31A5OriginalVariableOuterNoncluster_label31 F i hi
  have hRead (p : {j : Fin m // j ∉ F.grounds}) :
      cf31A5OriginalDoubledQuotientRank31 F (.inr (.inr p.val)) =
        cfRealExactGroundOutside31 F p := by
    simp only [cf31A5OriginalDoubledQuotientRank31,dif_neg p.property]
  by_cases hj : cf31A5AllAerialCollarClusterLabel31 F j
  · rw [ha,hRead a,cf31A5OriginalVariableOuterCluster_rank31 F j hj]
    exact (cf31A5OriginalVariableOuterMark_neOutside31 F a).symm
  · obtain ⟨c,hc⟩ := cf31A5OriginalVariableOuterNoncluster_label31 F j hj
    rw [ha,hc,hRead a,hRead c]
    intro e
    have ea : a = c := cf31A5OriginalVariableOuterOutside_injective31 F e
    exact hij (ha.trans ((congrArg (fun p : {j : Fin m // j ∉ F.grounds} =>
      (Sum.inr (Sum.inr p.val) : CFDoubleLabels31 b m)) ea).trans hc.symm))

variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

theorem cf31A5OriginalVariableOuterMixedRadius_zero_pos31
    (y : Fin (m-F.grounds.card+1) → ℝ) (hy : StrictMono y)
    (x : CF31A5InnerAmbient31 F) (S : CF31ARRTWRetainedSubset31 b m)
    (hS : ¬ ∀ i ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F i) :
    0 < cf31ARRTWClusterRadius31 S.val
      (cf31A5OriginalVariableOuterDoubled31 F ha hAll y (x,(0:ℝ))) := by
  have ho : ∃ i ∈ S.val, ¬ cf31A5AllAerialCollarClusterLabel31 F i := by
    by_contra h
    apply hS
    intro i hi
    by_contra hI
    exact h ⟨i,hi,hI⟩
  obtain ⟨i,hi,hiout⟩ := ho
  obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp S.property
  have hsecond : ∃ j ∈ S.val, i ≠ j := by
    by_cases e : i = j
    · exact ⟨k,hk,fun h => hjk (e.symm.trans h)⟩
    · exact ⟨j,hj,e⟩
  obtain ⟨q,hq,hiq⟩ := hsecond
  let v := cf31A5OriginalVariableOuterDoubled31 F ha hAll y (x,(0:ℝ))
  change 0 < cf31ARRTWClusterRadius31 S.val v
  refine cf31ARRTWLeafClusterRadius_pos31 S v ⟨i,hi⟩ ⟨q,hq⟩ ?_
  change v i ≠ v q
  rw [show v i = (y (cf31A5OriginalDoubledQuotientRank31 F i),0) from
      cf31A5OriginalVariableOuterDoubled_zeroRead31 F ha hAll y x i,
    show v q = (y (cf31A5OriginalDoubledQuotientRank31 F q),0) from
      cf31A5OriginalVariableOuterDoubled_zeroRead31 F ha hAll y x q]
  intro e
  exact cf31A5OriginalVariableOuterQuotientRank_ne31 F i q hiout hiq
    (hy.injective (congrArg (fun p : ℝ × ℝ => p.1) e))

#print axioms cf31A5OriginalVariableOuterQuotientRank_ne31
#print axioms cf31A5OriginalVariableOuterMixedRadius_zero_pos31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
