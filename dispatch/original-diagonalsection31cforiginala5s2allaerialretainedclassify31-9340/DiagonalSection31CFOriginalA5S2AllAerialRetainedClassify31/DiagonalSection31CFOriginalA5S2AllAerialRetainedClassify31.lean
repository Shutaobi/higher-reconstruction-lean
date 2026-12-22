import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialDoubledEndpoint31
import Batteries.Tactic.OpenPrivate

/-! In the actual all-aerial surviving real face the outer factor has
its merged ground label and exactly one other original ground label.
Consequently each retained doubled subset of size at least two is
entirely in the inner cluster or meets both blocks. No subset or
outside point is inserted to make the dichotomy exhaustive. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

open private cf31A5ZeroAirFactorGround31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialTwoGroundOuter31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))

include h y in
theorem cf31A5AllAerialOutsideGround_unique31
    (hAll : F.aerials = Finset.univ)
    (i j : {k : Fin m // k ∉ F.grounds}) : i = j := by
  have a0 : b+1-F.aerials.card = 0 := by
    rw [hAll,Finset.card_univ,Fintype.card_fin,Nat.sub_self]
  have hTwo : m-F.grounds.card+1 = 2 :=
    (cf31A5ZeroAirFactorGround31 (cfRealNearOuter31 F h) y a0
      (cfRealExactGroundMark31 F)).1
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

private theorem cf31A5AllAerialNonclusterGround31 (i : CFDoubleLabels31 b m)
    (hi : ¬ cf31A5AllAerialCollarClusterLabel31 F i) :
    ∃ j : {k : Fin m // k ∉ F.grounds}, i = .inr (.inr j.val) := by
  rcases i with i | (i | i)
  · exact (hi trivial).elim
  · exact (hi trivial).elim
  · exact ⟨⟨i,hi⟩,rfl⟩

include h y in
theorem cf31A5AllAerialRetainedSubset_classify31
    (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m) :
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
    obtain ⟨j,hj⟩ := cf31A5AllAerialNonclusterGround31 F a ai
    obtain ⟨k,hk⟩ := cf31A5AllAerialNonclusterGround31 F b bi
    have e := cf31A5AllAerialOutsideGround_unique31 F h y hAll j k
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
    obtain ⟨j,e⟩ := cf31A5AllAerialNonclusterGround31 F k hout
    exact hn ⟨j,e ▸ hk⟩

#print axioms cf31A5AllAerialOutsideGround_unique31
#print axioms cf31A5AllAerialRetainedSubset_classify31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
