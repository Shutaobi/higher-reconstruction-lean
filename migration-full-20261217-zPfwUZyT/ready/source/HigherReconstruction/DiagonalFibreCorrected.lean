import HigherReconstruction.DiagonalFibreProjection
import HigherReconstruction.DiagonalTargetRetract
noncomputable section
namespace HigherReconstruction.PointRecovery.Fibre
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect LaurentEvaluateOne
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ} {U V L K : Probe (R k I) p}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

namespace Corrector
variable [Fintype I] (P : Corrector L)

def pre (x : (Maps L K).X n) : (Maps L K).X n :=
  product (add_zero n) P.P x

def post (x : (Maps K L).X n) : (Maps K L).X n :=
  product (zero_add n) x P.P

theorem before (hK : Minimal K) (x : (Maps L K).X n) :
    (Maps L K).d n (P.pre x) ∈ origin L K (n+1) := by
  apply origin_of_read
  rw [at_d,pre,mul,read_of_origin _ hK,Matrix.zero_mul,Matrix.mul_assoc,P.right,
    Matrix.mul_zero]
  unfold twist
  split <;> simp

theorem after (hK : Minimal K) (x : (Maps K L).X n) :
    (Maps K L).d n (P.post x) ∈ origin K L (n+1) := by
  apply origin_of_read
  rw [at_d,post,mul,read_of_origin _ hK,Matrix.mul_zero,← Matrix.mul_assoc,P.left,
    Matrix.zero_mul]
  unfold twist
  split <;> simp

omit [Fintype I] in
theorem sandwich (d : B → ℤ) (x : ∀ i, (Maps L K).X (d i))
    (y : ∀ i, (Maps K L).X (-d i))
    (h : (∑ i, product (neg_add_cancel _) (x i) (y i)) = idMap L) :
    (∑ i, product (neg_add_cancel _) (P.pre (x i)) (P.post (y i))) - idMap L =
      (Maps L L).d (-1) P.H := by
  let z : (Maps L L).X 0 →ₗ[R k I] (Maps L L).X 0 :=
    (product (zero_add 0) P.P).comp ((product (zero_add 0)).flip P.P)
  have t := congrArg z h
  rw [map_sum] at t
  exact (congrArg (fun a => a - idMap L) t).trans P.deforms

#print axioms before
#print axioms after
#print axioms sandwich
end Corrector
end HigherReconstruction.PointRecovery.Fibre
end
