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
  have h := j_rise31 k (A:=A) (B:=B) q (Nat.le.step (Nat.le_refl t)) a
  change j k A B q (t+1) (GenericDiagram.along k (fun n => (stageChain k A B n).app q)
    (Nat.le.step (Nat.le_refl t)) a) = _ at h
  rw [GenericDiagram.along_succ,GenericDiagram.along_self] at h
  exact h

#print axioms cupColimit_j_successor31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
