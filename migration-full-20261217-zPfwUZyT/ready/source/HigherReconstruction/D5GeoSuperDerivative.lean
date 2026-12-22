import HigherReconstruction.D5GeoLaurentDG

/-! Integer-graded commutator with the odd matrix factorization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Unroll
open HigherReconstruction.BarCoderivation HigherReconstruction.BarMarked
  HigherReconstruction.HHPrimitive.COS
universe u
variable {K W : Type u} [Field K] [Ring W] [Algebra K W]

def deriv (K : Type u) [Field K] [Algebra K W] (δ : W) (i : ℤ) : W →ₗ[K] W :=
  LinearMap.mul K W δ - koszulSign K i • (LinearMap.mul K W).flip δ

theorem deriv_eq (δ : W) (i : ℤ) (x : W) :
    deriv K δ i x = δ*x - koszulSign K i • (x*δ) := rfl

theorem Leibniz (δ : W) (i j : ℤ) (x y : W) :
    deriv K δ (i+j) (x*y) = deriv K δ i x*y + koszulSign K i • (x*deriv K δ j y) := by
  rw [deriv_eq,deriv_eq,deriv_eq,koszulSign_add,sub_mul,mul_sub,smul_sub,
    smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc,mul_assoc,mul_assoc]
  abel

theorem deriv_even (δ : W) {i : ℤ} (h : i%2=0) (x : W) :
    deriv K δ i x = δ*x-x*δ := by simp only [deriv_eq,koszulSign,h,if_true,one_smul]

theorem deriv_odd (δ : W) {i : ℤ} (h : i%2=1) (x : W) :
    deriv K δ i x = δ*x+x*δ := by
  rw [deriv_eq,koszulSign,if_neg (show i%2≠0 by omega),neg_one_smul,sub_neg_eq_add]


end Unroll
end HigherReconstruction.D5Contact.Formal.Geometry
