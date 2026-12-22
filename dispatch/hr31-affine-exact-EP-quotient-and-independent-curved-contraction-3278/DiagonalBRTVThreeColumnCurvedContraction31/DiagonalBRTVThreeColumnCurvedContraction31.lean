import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.NoncommRing

/-! The finite correction for a graded split three-column curved
totalization. In its application D² is scalar, and the defect Dh+hD-1
strictly lowers one column. No ordinary acyclic-to-curved implication
is used without the three-column nilpotence condition. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
universe v

variable {A : Type v} [Ring A]

def threeColumnCorrectedContraction31 (D h : A) : A :=
  let N := D*h + h*D - 1
  h * (1 - N + N*N)

theorem threeColumnCorrectedContraction_eq31 (D h : A)
    (hcent : D*D*h = h*(D*D)) (hnil : (D*h + h*D - 1)^3 = 0) :
    D*threeColumnCorrectedContraction31 D h + threeColumnCorrectedContraction31 D h * D = 1 := by
  let N := D*h+h*D-1
  let Q := 1-N+N*N
  have hN : Commute D N := by
    show D*N = N*D
    apply sub_eq_zero.mp
    calc
      D*N - N*D = D*D*h-h*(D*D) := by dsimp only [N]; noncomm_ring
      _ = 0 := sub_eq_zero.mpr hcent
  have hQ : Commute D Q := (Commute.one_right D).sub_right hN |>.add_right (hN.mul_right hN)
  have e : D*h+h*D = 1+N := by dsimp only [N]; noncomm_ring
  have ez : N*N*N = 0 := by simpa only [pow_succ, pow_zero, one_mul] using hnil
  change D*(h*Q) + (h*Q)*D = 1
  calc
    _ = D*(h*Q) + h*(D*Q) := by rw [mul_assoc h Q D, ← hQ.eq]
    _ = (D*h+h*D)*Q := by noncomm_ring
    _ = (1+N)*Q := congrArg (fun z => z*Q) e
    _ = 1+N*N*N := by dsimp only [Q]; noncomm_ring
    _ = 1 := by rw [ez, add_zero]

#print axioms threeColumnCorrectedContraction_eq31
end HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
end
