import HigherReconstruction.DiagonalBRTVMatrixArrow

/-! The literal parity-shift of the original finite matrix
factorization. The labels and matrices are the genuine original ones:
the same index set, weight plus one, and differential minus D. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q : Factor A f)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalSuspendShape31 : Shape where
  idx := Q.size.idx
  w a := Q.size.w a+1

def literalSuspendMatrix31 : Matrix (literalSuspendShape31 Q).idx (literalSuspendShape31 Q).idx A :=
  -Q.D

theorem literalSuspendMatrix_odd31 :
    literalSuspendMatrix31 Q ∈ (literalSuspendShape31 Q).entries (literalSuspendShape31 Q) A 1 := by
  apply ((literalSuspendShape31 Q).parity (literalSuspendShape31 Q) A _ 1).mpr
  intro a b hab
  change (1+(Q.size.w a+1))%2 ≠ (Q.size.w b+1)%2 at hab
  change -Q.D a b = 0
  exact neg_eq_zero.mpr ((Q.size.parity Q.size A Q.D 1).mp Q.odd a b (by omega))

open scoped Classical in
theorem literalSuspendMatrix_sq31 :
    literalSuspendMatrix31 Q * literalSuspendMatrix31 Q =
      f • (1 : Matrix (literalSuspendShape31 Q).idx (literalSuspendShape31 Q).idx A) := by
  have h : (-Q.D)*(-Q.D) = f • (1 : Matrix Q.size.idx Q.size.idx A) := by
    rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg]
    exact Q.square
  have one_irrel (d e : DecidableEq Q.size.idx) :
      (letI := d; (1 : Matrix Q.size.idx Q.size.idx A)) =
      (letI := e; (1 : Matrix Q.size.idx Q.size.idx A)) := by
    rw [Subsingleton.elim d e]
  first
  | exact h
  | exact h.trans (congrArg (fun x : Matrix Q.size.idx Q.size.idx A => f • x) (one_irrel _ _))

def literalSuspendFactor31 : Factor A f := by
  classical
  exact ⟨literalSuspendShape31 Q,literalSuspendMatrix31 Q,
    literalSuspendMatrix_odd31 Q,literalSuspendMatrix_sq31 Q⟩

#print axioms literalSuspendMatrix_odd31
#print axioms literalSuspendMatrix_sq31
#print axioms literalSuspendFactor31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
