import HigherReconstruction.DiagonalFibreReadout
import HigherReconstruction.DiagonalFibreInverse
noncomputable section
namespace HigherReconstruction.PointRecovery.Fibre
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect LaurentEvaluateOne
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ} {U V L K : Probe (R k I) p}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

/-- Lift only the odd part of a generalized inverse. In an odd slot of
d h d all its potentially contributing middle entries are odd. -/
theorem odd_inverse (d : (Maps U U).X 1) :
    ∃ h : (Maps U U).X (-1), read d * read h * read d = read d := by
  obtain ⟨G,hG⟩ := matrix_inverse (read d)
  obtain ⟨h,hh⟩ := lift (U:=U) (V:=U) (-1) G
  refine ⟨h,?_⟩
  ext i j
  by_cases e : 2*((1+U.frame.w i-U.frame.w j)/2) = 1+U.frame.w i-U.frame.w j
  · refine Eq.trans ?_ (congrArg (fun x : Matrix U.frame.idx U.frame.idx k => x i j) hG)
    simp only [Matrix.mul_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases left : 2*((1+U.frame.w i-U.frame.w b)/2) = 1+U.frame.w i-U.frame.w b
    · by_cases right : 2*((1+U.frame.w a-U.frame.w j)/2) = 1+U.frame.w a-U.frame.w j
      · rw [hh b a (by omega)]
      · rw [odd_zero d a j right,mul_zero,mul_zero]
    · simp only [odd_zero d i b left,zero_mul]
  · rw [← mul (show (1:ℤ)+ -1=0 by decide) h d,
      ← mul (zero_add 1) d,odd_zero _ i j e,odd_zero d i j e]

theorem square {F : R k I} (h : constantCoeff F = 0) (T : Probe (R k I) (curvature F)) :
    read (differential T) * read (differential T) = 0 := by
  rw [← mul rfl]
  ext i j
  rw [value]
  change atOne k I (T.frame.b.repr (T.obj.D (T.obj.D (T.frame.b j))) i) = 0
  have h₀ : atOne k I (curvature F) = 0 := (at_one 1 F).trans h
  rw [T.obj.square,map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,h₀,zero_mul]

#print axioms odd_inverse
#print axioms square
end HigherReconstruction.PointRecovery.Fibre
end
