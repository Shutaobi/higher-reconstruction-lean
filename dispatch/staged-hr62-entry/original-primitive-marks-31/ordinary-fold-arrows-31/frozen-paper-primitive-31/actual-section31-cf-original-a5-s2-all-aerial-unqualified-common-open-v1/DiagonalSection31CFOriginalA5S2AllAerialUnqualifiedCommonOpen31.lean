import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedMixedShape31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialMixedCommonOpen31

/-! The true one-exterior-ground condition, not graph Clean, provides
a finite common positive-moment neighborhood for every mixed retained
factor of this original 3051 collar. Strict positivity at the face
uses exactly one genuinely retained outside label. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)

theorem cf31A5AllAerialUnqualifiedOutsideGround_unique31
    (hTwo : m-F.grounds.card+1 = 2)
    (i j : {k : Fin m // k ∉ F.grounds}) : i = j := by
  have before := (cfRealExactGroundMark31 F).isLt
  rw [cfRealExactGroundMark_rank31 F,hTwo] at before
  have hi : (cfRealExactGroundOutside31 F i).val < 2 :=
    lt_of_lt_of_le (cfRealExactGroundOutside31 F i).isLt hTwo.le
  have hj : (cfRealExactGroundOutside31 F j).val < 2 :=
    lt_of_lt_of_le (cfRealExactGroundOutside31 F j).isLt hTwo.le
  have hni := (cfRealExactGroundOutside_rank31 F i).1
  have hnj := (cfRealExactGroundOutside_rank31 F j).1
  have er : (cfRealExactGroundOutside31 F i).val =
      (cfRealExactGroundOutside31 F j).val := by omega
  have fe : cfRealExactGroundOutside31 F i = cfRealExactGroundOutside31 F j := Fin.ext er
  have eq := congrArg (cfRealFaceOuterGroundEquiv31 F) fe
  change (cfRealFaceOuterGroundEquiv31 F) ((cfRealFaceOuterGroundEquiv31 F).symm (some i)) =
    (cfRealFaceOuterGroundEquiv31 F) ((cfRealFaceOuterGroundEquiv31 F).symm (some j)) at eq
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at eq
  exact Option.some.inj eq

private theorem cf31A5AllAerialUnqualifiedNonclusterGround31 (i : CFDoubleLabels31 b m)
    (hi : ¬ cf31A5AllAerialCollarClusterLabel31 F i) :
    ∃ j : {k : Fin m // k ∉ F.grounds}, i = .inr (.inr j.val) := by
  rcases i with i | (i | i)
  · exact (hi trivial).elim
  · exact (hi trivial).elim
  · exact ⟨⟨i,hi⟩,rfl⟩

theorem cf31A5AllAerialUnqualifiedRetainedSubset_classify31
    (hTwo : m-F.grounds.card+1 = 2) (S : CF31ARRTWRetainedSubset31 b m) :
    (∀ i ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F i) ∨
      (∃ i : ↥S.val, cf31A5AllAerialCollarClusterLabel31 F i.val ∧
        ∃ j : {k : Fin m // k ∉ F.grounds}, .inr (.inr j.val) ∈ S.val) := by
  classical
  have hinside : ∃ i : ↥S.val, cf31A5AllAerialCollarClusterLabel31 F i.val := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp S.property
    by_cases ai : cf31A5AllAerialCollarClusterLabel31 F a
    · exact ⟨⟨a,ha⟩,ai⟩
    by_cases bi : cf31A5AllAerialCollarClusterLabel31 F b
    · exact ⟨⟨b,hb⟩,bi⟩
    obtain ⟨j,hj⟩ := cf31A5AllAerialUnqualifiedNonclusterGround31 F a ai
    obtain ⟨k,hk⟩ := cf31A5AllAerialUnqualifiedNonclusterGround31 F b bi
    have e := cf31A5AllAerialUnqualifiedOutsideGround_unique31 F hTwo j k
    rw [e,← hk] at hj
    exact (hab hj).elim
  by_cases hs : ∀ i ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F i
  · exact Or.inl hs
  · obtain ⟨i,hi⟩ := hinside
    refine Or.inr ⟨i,hi,?_⟩
    by_contra hn
    apply hs
    intro k hk
    by_contra hout
    obtain ⟨j,e⟩ := cf31A5AllAerialUnqualifiedNonclusterGround31 F k hout
    exact hn ⟨j,e ▸ hk⟩


variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

def cf31A5AllAerialUnqualifiedCommonOpen31 : Set (CF31A5PositiveAmbient31 F) :=
  cf31A5OriginalUnqualifiedGapOpen31 F ∩
    ⋂ S : CF31A5AllAerialMixedRetained31 F,
      cf31A5AllAerialUnqualifiedMixedPositiveMoment31 F ha hAll S.val

theorem cf31A5AllAerialUnqualifiedCommonOpen_isOpen31 :
    IsOpen (cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll) :=
  (cf31A5OriginalUnqualifiedGapOpen_isOpen31 F).inter
    (isOpen_iInter_of_finite (fun S : CF31A5AllAerialMixedRetained31 F =>
      cf31A5AllAerialUnqualifiedMixedPositiveMoment_isOpen31 F ha hAll S.val))

theorem cf31A5AllAerialUnqualifiedCommonOpen_zero31
    (hTwo : m-F.grounds.card+1 = 2)
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) :
    (x.val,0) ∈ cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll := by
  refine ⟨cf31A5OriginalUnqualifiedGapOpen_zero31 F x,Set.mem_iInter.mpr ?_⟩
  intro S
  rcases cf31A5AllAerialUnqualifiedRetainedSubset_classify31 F hTwo S.val with hi | hi
  · exact (S.property hi).elim
  · obtain ⟨i,hi,j,hj⟩ := hi
    exact Real.sqrt_pos.mp
      (cf31A5OriginalUnqualifiedMixedRadius_zero_pos31 F ha hAll hTwo x.val S.val i hi j hj)

#print axioms cf31A5AllAerialUnqualifiedOutsideGround_unique31
#print axioms cf31A5AllAerialUnqualifiedRetainedSubset_classify31
#print axioms cf31A5AllAerialUnqualifiedCommonOpen_isOpen31
#print axioms cf31A5AllAerialUnqualifiedCommonOpen_zero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
