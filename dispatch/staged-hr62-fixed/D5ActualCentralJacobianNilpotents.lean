import Mathlib.Tactic.Ring
import Mathlib.Algebra.GroupWithZero.Units

/-! The actual D5 central-coordinate pattern (y rather than z is
the quartic coordinate). Vanishing of the two retained relative
partials and of F makes all three coordinates nilpotent. This is
a support bound; the genuine t=0 identification is a separate
comparison, and the lemma does not claim normality by itself. -/
namespace HigherReconstruction.D5ActualAffine
universe u
variable {R : Type u} [CommRing R]

theorem actualD5_central_cut_yz_zero (two : IsUnit (2 : R)) {y z : R}
    (dz : 2 * (y * z) = 0) : y * z = 0 := by
  have h : (2 : R) * (y * z) = 2 * 0 := dz.trans (mul_zero _).symm
  exact two.mul_left_cancel h

theorem actualD5_central_cut_nilpotents (two : IsUnit (2 : R)) (x y z : R)
    (F : x ^ 2 + y * z ^ 2 - y ^ 4 = 0)
    (dy : z ^ 2 - 4 * y ^ 3 = 0)
    (dz : 2 * (y * z) = 0) : x ^ 2 = 0 ∧ y ^ 4 = 0 ∧ z ^ 3 = 0 := by
  have hyz : y * z = 0 := actualD5_central_cut_yz_zero two dz
  have hz2 : z ^ 2 = 4 * y ^ 3 := sub_eq_zero.mp dy
  have h4 : IsUnit (4 : R) := by
    convert two.mul two using 1
    norm_num
  have hyz2 : y * z ^ 2 = 0 := by
    calc
      _ = (y * z) * z := by ring
      _ = _ := by rw [hyz, zero_mul]
  have hy4 : y ^ 4 = 0 := by
    apply h4.mul_left_cancel
    calc
      4 * y ^ 4 = y * (4 * y ^ 3) := by ring
      _ = y * z ^ 2 := congrArg (fun v : R => y * v) hz2.symm
      _ = 4 * 0 := hyz2.trans (mul_zero _).symm
  have hz3 : z ^ 3 = 0 := by
    calc
      _ = z * z ^ 2 := by ring
      _ = z * (4 * y ^ 3) := congrArg (fun v : R => z * v) hz2
      _ = (4 * y ^ 2) * (y * z) := by ring
      _ = _ := by rw [hyz, mul_zero]
  have hx2 : x ^ 2 = 0 := by simpa only [hyz2, hy4, add_zero, sub_zero] using F
  exact ⟨hx2,hy4,hz3⟩

#print axioms actualD5_central_cut_yz_zero
#print axioms actualD5_central_cut_nilpotents
end HigherReconstruction.D5ActualAffine
