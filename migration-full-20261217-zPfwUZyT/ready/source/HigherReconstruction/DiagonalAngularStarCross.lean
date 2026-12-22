import HigherReconstruction.DiagonalAngularStarParity
import HigherReconstruction.DiagonalAngularStarProgram
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

def value (j : I) (r a b : ℤ) : Exterior k I :=
  period k (r+b+a) • ((2:k)⁻¹ • (b:k) • theta k j)

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem collect_period (r a b : ℤ) (x : Exterior k I) :
    period k (r+b) • ((2:k)⁻¹ • (b:k) • period k a • x) =
      period k (r+b+a) • ((2:k)⁻¹ • (b:k) • x) := by
  rw [smul_comm (b:k) (period k a),smul_comm ((2:k)⁻¹) (period k a),
    ← mul_smul (period k (r+b)),periods]

theorem odd_pair (i : I) (r a b : ℤ) :
    readTwo B (Cut.singleton B o (mixedKey i r))
      (period k a • theta k i) (period k b • (1:Exterior k I)) =
        period k (r+b+a) • ((2:k)⁻¹ • (b:k) • (1:Exterior k I)) := by
  rw [right_constant,dgrade_odd,smul_neg,smul_neg,smul_neg,neg_neg,collect_period]

theorem even_pair (i j : I) (hij : i ≠ j) (r a b : ℤ) :
    readTwo B (Cut.singleton B o (mixedKey i r))
      (period k a • (theta k i * theta k j)) (period k b • (1:Exterior k I)) =
        -(value j r a b) := by
  rw [right_constant,dgrade_even i j hij,collect_period]
  rfl

theorem reverse_pair (i j : I) (hij : i ≠ j) (r a b : ℤ) :
    readTwo B (Cut.singleton B o (mixedKey i r)) (period k b • (1:Exterior k I))
      (period k a • (theta k i * theta k j)) =
        value j r a b := by
  rw [left_constant,deriv_shift,D_cons,dtheta,if_neg hij,if_pos rfl,mul_zero,sub_zero,
    collect_period]
  rfl

theorem value_ne (j : I) (r a b : ℤ) (h : b ≠ 0) : value (k:=k) j r a b ≠ 0 := by
  have e : theta k j ≠ 0 := by
    intro he
    have hs := dtheta (k:=k) j j
    rw [he,map_zero,if_pos rfl] at hs
    exact zero_ne_one hs
  intro hz
  have hv := congrArg (fun x : Exterior k I => period k (-(r+b+a)) • x) hz
  simp only [value,← mul_smul (period k (-(r+b+a))),periods,neg_add_cancel,smul_zero,
    show period k 0 = 1 from rfl,one_smul] at hv
  exact (smul_ne_zero (inv_ne_zero (two_ne_zero : (2:k) ≠ 0))
    (smul_ne_zero (Int.cast_ne_zero.mpr h) e)) hv

namespace Analytic
variable [LinearOrder K] {P : Palette k I} (A : Analytic K k)
    (ground : ∀ m, List (Ground k m)) (S : Schedule P)

theorem check_binary (i j : I) (hij : i ≠ j) (r a b : ℤ) (hb : b ≠ 0) :
    let f := readTwo P ((A.program o ground S).mixed.row o A.volumes [mixedKey i r])
    let X := period k a • (theta k i * theta k j)
    let Y := period k b • (1:Exterior k I)
    f X Y = -(value j r a b) ∧ f Y X = value j r a b ∧ f Y X ≠ 0 := by
  rw [A.first_all o ground S]
  exact ⟨even_pair P o i j hij r a b, reverse_pair P o i j hij r a b,
    by rw [reverse_pair P o i j hij r a b];exact value_ne j r a b hb⟩

#print axioms odd_pair
#print axioms even_pair
#print axioms reverse_pair
#print axioms value_ne
#print axioms check_binary
end Analytic

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

