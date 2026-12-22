import HigherReconstruction.DiagonalSection31CFOriginalA5S2PositiveAmbientGerm31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInternalEllipsoid31
import HigherReconstruction.HRMarkedCFRealActualFactorAdmissibility31
import Batteries.Tactic.OpenPrivate

/-! An internal retained ellipsoid in the actual S₂ collar uses the
same inner graph's original labels. Its doubled points are separated
by the true inner chart's positive heights, distinct aerials and
ordered grounds. No positive outer scale or choice of new chart is
needed for this internal radius. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)

open private cf31A5AllAerialInternal_mem31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInternalEllipsoid31

/-- Both copies of an aerial label use the same inner aerial index;
an already retained real label uses the actual inner ground index. -/
def cf31A5AllAerialInternalLabel31
    (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)
    (hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j) :
    ↥S.val → CFDoubleLabels31 (F.aerials.card-1) F.grounds.card
  | ⟨.inl i,_⟩ => .inl (Fin.cast (Nat.sub_add_cancel ha).symm
      ((cfActualRealFaceLabels31 F).ia.symm ⟨i,cf31A5AllAerialInternal_mem31 F hAll i⟩))
  | ⟨.inr (.inl i),_⟩ => .inr (.inl (Fin.cast (Nat.sub_add_cancel ha).symm
      ((cfActualRealFaceLabels31 F).ia.symm ⟨i,cf31A5AllAerialInternal_mem31 F hAll i⟩)))
  | ⟨.inr (.inr j),hj⟩ => .inr (.inr
      ((cfActualRealFaceLabels31 F).ig.symm ⟨j,hS (.inr (.inr j)) hj⟩))

private theorem cf31A5AllAerialInternalAir_injective31 (hAll : F.aerials = Finset.univ) :
    Function.Injective (fun i : Fin (b+1) => Fin.cast (Nat.sub_add_cancel ha).symm
      ((cfActualRealFaceLabels31 F).ia.symm ⟨i,cf31A5AllAerialInternal_mem31 F hAll i⟩)) := by
  intro i j e
  have e' := congrArg (Fin.cast (Nat.sub_add_cancel ha)) e
  have ee : (cfActualRealFaceLabels31 F).ia.symm ⟨i,cf31A5AllAerialInternal_mem31 F hAll i⟩ =
      (cfActualRealFaceLabels31 F).ia.symm ⟨j,cf31A5AllAerialInternal_mem31 F hAll j⟩ := by
    apply Fin.ext
    exact congrArg Fin.val e'
  exact congrArg Subtype.val ((cfActualRealFaceLabels31 F).ia.symm.injective ee)

theorem cf31A5AllAerialInternalLabel_injective31
    (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)
    (hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j) :
    Function.Injective (cf31A5AllAerialInternalLabel31 F ha hAll S hS) := by
  rintro ⟨i,hi⟩ ⟨j,hj⟩ e
  apply Subtype.ext
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp only [cf31A5AllAerialInternalLabel31,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl] at e ⊢
  · exact cf31A5AllAerialInternalAir_injective31 F ha hAll e
  · exact cf31A5AllAerialInternalAir_injective31 F ha hAll e
  · have e' := (cfActualRealFaceLabels31 F).ig.symm.injective e
    exact congrArg Subtype.val e'

def cf31A5AllAerialInternalFactorConfig31
    (X : (cfRealNearInner31 F h).X (K:=ℝ)) :
    CFConfPlus31 ℝ (F.aerials.card-1) F.grounds.card where
  air i := cfRealFactorPoint31 (cfRealNearInner31 F h) X
    (.inl (Fin.cast (Nat.sub_add_cancel ha) i))
  real j := (cfRealFactorPoint31 (cfRealNearInner31 F h) X (.inr j)).1
  positive i := cfRealActualFactorAirPositive31 (cfRealNearInner31 F h) X _
  distinct := by
    intro i j e
    have e' := cfRealActualFactorAirInjective31 (cfRealNearInner31 F h) X e
    apply Fin.ext
    exact congrArg (fun x : Fin F.aerials.card => x.val) e'
  ordered := cfRealActualFactorGroundIncreasing31 (cfRealNearInner31 F h) X

theorem cf31A5AllAerialInternalDoublePoint_factorRead31
    (X : (cfRealNearInner31 F h).X (K:=ℝ))
    (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)
    (hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j) (j : ↥S.val) :
    cf31A5AllAerialInternalDoublePoint31 F h X hAll S hS j =
      cf31DoubleOpenPoint (cf31A5AllAerialInternalFactorConfig31 F h ha X)
        (cf31A5AllAerialInternalLabel31 F ha hAll S hS j) := by
  let B := cfRealNearInner31 F h
  rcases j with ⟨j,hj⟩
  rcases j with j | (j | j)
  · let i := (cfActualRealFaceLabels31 F).ia.symm ⟨j,cf31A5AllAerialInternal_mem31 F hAll j⟩
    change cfRealFactorPoint31 B X (.inl i) =
      cfRealFactorPoint31 B X (.inl (Fin.cast (Nat.sub_add_cancel ha)
        (Fin.cast (Nat.sub_add_cancel ha).symm i)))
    have ei : Fin.cast (Nat.sub_add_cancel ha) (Fin.cast (Nat.sub_add_cancel ha).symm i) = i :=
      Fin.ext rfl
    rw [ei]
  · let i := (cfActualRealFaceLabels31 F).ia.symm ⟨j,cf31A5AllAerialInternal_mem31 F hAll j⟩
    change bar (cfRealFactorPoint31 B X (.inl i)) =
      bar (cfRealFactorPoint31 B X (.inl (Fin.cast (Nat.sub_add_cancel ha)
        (Fin.cast (Nat.sub_add_cancel ha).symm i))))
    have ei : Fin.cast (Nat.sub_add_cancel ha) (Fin.cast (Nat.sub_add_cancel ha).symm i) = i :=
      Fin.ext rfl
    rw [ei]
  · let i := (cfActualRealFaceLabels31 F).ig.symm ⟨j,hS (.inr (.inr j)) hj⟩
    change cfRealFactorPoint31 B X (.inr i) = ((cfRealFactorPoint31 B X (.inr i)).1,0)
    exact Prod.ext rfl (cfRealFactorPoint_ground31 B X i)

include ha in
theorem cf31A5AllAerialInternalDoublePoint_injective31
    (X : (cfRealNearInner31 F h).X (K:=ℝ))
    (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)
    (hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j) :
    Function.Injective (cf31A5AllAerialInternalDoublePoint31 F h X hAll S hS) := by
  intro i j e
  apply cf31A5AllAerialInternalLabel_injective31 F ha hAll S hS
  apply cf31DoubleOpenPoint_injective (cf31A5AllAerialInternalFactorConfig31 F h ha X)
  exact (cf31A5AllAerialInternalDoublePoint_factorRead31 F h ha X hAll S hS i).symm.trans
    (e.trans (cf31A5AllAerialInternalDoublePoint_factorRead31 F h ha X hAll S hS j))

include ha in
theorem cf31A5AllAerialInternalFactorRadius_pos31
    (X : (cfRealNearInner31 F h).X (K:=ℝ))
    (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)
    (hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j) :
    0 < cf31ARRTWClusterRadius31 (Finset.univ : Finset ↥S.val)
      (cf31A5AllAerialInternalDoublePoint31 F h X hAll S hS) := by
  have hs : 1 < (Finset.univ : Finset ↥S.val).card := by
    rw [Finset.card_univ,Fintype.card_coe]
    exact S.property
  exact cf31ARRTWClusterRadius_pos31 _ hs _
    (cf31A5AllAerialInternalDoublePoint_injective31 F h ha X hAll S hS)

#print axioms cf31A5AllAerialInternalLabel_injective31
#print axioms cf31A5AllAerialInternalDoublePoint_factorRead31
#print axioms cf31A5AllAerialInternalDoublePoint_injective31
#print axioms cf31A5AllAerialInternalFactorRadius_pos31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
