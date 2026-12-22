import HigherReconstruction.DiagonalBRTVCWBoundedSingularCofinal31

/-! The actual adjacent structure map is killed by passage to the
same full SY module colimit. This is separate from either operand
of the cup construction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularStage (Carrier transitionStage)
open BoundedSingularStageComplex (stageChain)
open BoundedSingularHom (j j_rise31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

theorem cupColimit_j_successor31 (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    j k A B q (t+1) (transitionStage k q t a) = j k A B q t a := by
  let step := fun n => (stageChain k A B n).app q
  have h := j_rise31 k (A:=A) (B:=B) q (Nat.le.step (Nat.le_refl t)) a
  change j k A B q (t+1) (GenericDiagram.along k step (Nat.le.step (Nat.le_refl t)) a) = _ at h
  have hs : GenericDiagram.along k step (Nat.le.step (Nat.le_refl t)) a =
      transitionStage k (A:=A) (B:=B) q t a :=
    (GenericDiagram.along_succ k step (Nat.le_refl t) a).trans
      (congrArg (step t) (GenericDiagram.along_self k step t a))
  exact (congrArg (j k A B q (t+1)) hs).symm.trans h

#print axioms cupColimit_j_successor31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
