import HROriginalKMLocalPullbackToGlobal

/-! Exact fibre of a chosen overlap, with a specified source and both
specified restrictions. This avoids assuming a pullback instance or
changing the chosen affine overlap when passing to the fibre. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.HROriginalKMExactFibrePair
universe u v
variable {C : Type u} [Category.{v} C]

structure Data (A B P X S T A' B' P' X' : C) where
  jA : A ⟶ X
  jB : B ⟶ X
  l : P ⟶ A
  r : P ⟶ B
  π : X ⟶ S
  ρ : T ⟶ S
  aA : A' ⟶ A
  bB : B' ⟶ B
  pP : P' ⟶ P
  xX : X' ⟶ X
  aT : A' ⟶ T
  bT : B' ⟶ T
  pT : P' ⟶ T
  xT : X' ⟶ T
  iA : A' ⟶ X'
  iB : B' ⟶ X'
  l' : P' ⟶ A'
  r' : P' ⟶ B'
  oldPair : IsPullback l r jA jB
  full : IsPullback xX xT π ρ
  aFibre : IsPullback aA aT (jA ≫ π) ρ
  bFibre : IsPullback bB bT (jB ≫ π) ρ
  pairFibre : IsPullback pP pT ((l ≫ jA) ≫ π) ρ
  reads_aX : iA ≫ xX = aA ≫ jA
  reads_bX : iB ≫ xX = bB ≫ jB
  reads_aT : iA ≫ xT = aT
  reads_bT : iB ≫ xT = bT
  reads_lA : l' ≫ aA = pP ≫ l
  reads_rB : r' ≫ bB = pP ≫ r
  reads_lT : l' ≫ aT = pT
  reads_rT : r' ≫ bT = pT

variable {A B P X S T A' B' P' X' : C} (H : Data A B P X S T A' B' P' X')

private theorem Data.w : H.l' ≫ H.iA = H.r' ≫ H.iB := by
  apply H.full.hom_ext
  · rw [Category.assoc, Category.assoc, H.reads_aX, H.reads_bX, ← Category.assoc, ← Category.assoc,
      H.reads_lA, H.reads_rB, Category.assoc, Category.assoc, H.oldPair.w]
  · rw [Category.assoc, Category.assoc, H.reads_aT, H.reads_bT, H.reads_lT, H.reads_rT]

private theorem Data.cone_reads_old (Q : PullbackCone H.iA H.iB) :
    (Q.fst ≫ H.aA) ≫ H.jA = (Q.snd ≫ H.bB) ≫ H.jB := by
  have h := congrArg (fun z => z ≫ H.xX) Q.condition
  change (Q.fst ≫ H.iA) ≫ H.xX = (Q.snd ≫ H.iB) ≫ H.xX at h
  rw [Category.assoc, Category.assoc, H.reads_aX, H.reads_bX, ← Category.assoc, ← Category.assoc] at h
  exact h

private theorem Data.cone_reads_field (Q : PullbackCone H.iA H.iB) :
    Q.fst ≫ H.aT = Q.snd ≫ H.bT := by
  have h := congrArg (fun z => z ≫ H.xT) Q.condition
  change (Q.fst ≫ H.iA) ≫ H.xT = (Q.snd ≫ H.iB) ≫ H.xT at h
  rw [Category.assoc, Category.assoc, H.reads_aT, H.reads_bT] at h
  exact h

private def Data.oldLift (Q : PullbackCone H.iA H.iB) : Q.pt ⟶ P :=
  H.oldPair.lift (Q.fst ≫ H.aA) (Q.snd ≫ H.bB) (H.cone_reads_old Q)

private theorem Data.oldLift_l (Q : PullbackCone H.iA H.iB) :
    H.oldLift Q ≫ H.l = Q.fst ≫ H.aA := H.oldPair.lift_fst _ _ _

private theorem Data.oldLift_r (Q : PullbackCone H.iA H.iB) :
    H.oldLift Q ≫ H.r = Q.snd ≫ H.bB := H.oldPair.lift_snd _ _ _

private theorem Data.newLift_w (Q : PullbackCone H.iA H.iB) :
    H.oldLift Q ≫ ((H.l ≫ H.jA) ≫ H.π) = (Q.fst ≫ H.aT) ≫ H.ρ := by
  calc
    _ = (H.oldLift Q ≫ H.l) ≫ (H.jA ≫ H.π) := by simp only [Category.assoc]
    _ = (Q.fst ≫ H.aA) ≫ (H.jA ≫ H.π) := by rw [H.oldLift_l]
    _ = _ := by simp only [Category.assoc, H.aFibre.w]

private def Data.newLift (Q : PullbackCone H.iA H.iB) : Q.pt ⟶ P' :=
  H.pairFibre.lift (H.oldLift Q) (Q.fst ≫ H.aT) (H.newLift_w Q)

private theorem Data.newLift_pP (Q : PullbackCone H.iA H.iB) :
    H.newLift Q ≫ H.pP = H.oldLift Q := H.pairFibre.lift_fst _ _ _

private theorem Data.newLift_pT (Q : PullbackCone H.iA H.iB) :
    H.newLift Q ≫ H.pT = Q.fst ≫ H.aT := H.pairFibre.lift_snd _ _ _

theorem Data.isPullback : IsPullback H.l' H.r' H.iA H.iB := by
  refine ⟨⟨H.w⟩, ⟨?_⟩⟩
  refine PullbackCone.IsLimit.mk H.w H.newLift ?_ ?_ ?_
  · intro Q
    apply H.aFibre.hom_ext
    · rw [Category.assoc, H.reads_lA, ← Category.assoc, H.newLift_pP, H.oldLift_l]
    · rw [Category.assoc, H.reads_lT, H.newLift_pT]
  · intro Q
    apply H.bFibre.hom_ext
    · rw [Category.assoc, H.reads_rB, ← Category.assoc, H.newLift_pP, H.oldLift_r]
    · rw [Category.assoc, H.reads_rT, H.newLift_pT, H.cone_reads_field]
  · intro Q m hl hr
    apply H.pairFibre.hom_ext
    · apply H.oldPair.hom_ext

      · calc
          (m ≫ H.pP) ≫ H.l = (m ≫ H.l') ≫ H.aA := by
            simp only [Category.assoc, H.reads_lA]
          _ = Q.fst ≫ H.aA := by rw [hl]
          _ = (H.newLift Q ≫ H.pP) ≫ H.l := by rw [H.newLift_pP, H.oldLift_l]
      · calc
          (m ≫ H.pP) ≫ H.r = (m ≫ H.r') ≫ H.bB := by
            simp only [Category.assoc, H.reads_rB]
          _ = Q.snd ≫ H.bB := by rw [hr]
          _ = (H.newLift Q ≫ H.pP) ≫ H.r := by rw [H.newLift_pP, H.oldLift_r]
    · calc
        m ≫ H.pT = (m ≫ H.l') ≫ H.aT := by rw [Category.assoc, H.reads_lT]
        _ = Q.fst ≫ H.aT := by rw [hl]
        _ = H.newLift Q ≫ H.pT := (H.newLift_pT Q).symm

#print axioms Data.isPullback
end HigherReconstruction.HROriginalKMExactFibrePair
