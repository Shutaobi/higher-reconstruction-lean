import HigherReconstruction.HHAngularCFExhaustive

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration



namespace Cross


variable [LinearOrder K] (o : Weight.Labels I) (P : Palette k I)
variable (j : Fin (b+1) → Key I) (w : Fin m → E P) (v : Measure K k b m)
    (G : Graph b m) (c : Colour b m I)

/-- Term of the ordered tensor expansion for an arbitrary representative. -/
def tensor : Exterior k I :=
  (v.weight G * Weight.χ k (globalPhase o j m)) •
    run P G c (stock (profile j)) (exactDegree P j w)
      (sample o j w) (reverseSlots b m)

theorem tensor_eq :
    tensor o P j w v G c = Weight.χ k (CF.suspend (Taylor.internal P false ∘ w)) •
      (if binds G c (profile j) then Cubic.tensor P o j w v G c else 0) := by
  unfold tensor
  split
  · rename_i h
    rw [live _ _ _ _ _ _ h]
    simp only [Cubic.tensor,exponent,values,arrival,← mul_smul]
    have f (i : Fin (b+1)) :
        originalDegree G c (exactDegree P j w) i = Grid.deg (j i)+1 := h.total_degree w i
    have z : groundDegree (exactDegree P j w) = Taylor.internal P false ∘ w := rfl
    simp only [f,z,globalPhase]
    congr 1
    rw [show eulerMove o (profile j) +
          (((∑ i,(Grid.deg (j i)+1))-1)*(m:ℤ) +
            ∑ e,operator G c (exactDegree P j w) e - exchanges b m +
            CF.suspend (Taylor.internal P false ∘ w)) =
          eulerMove o (profile j) + (((∑ i,(Grid.deg (j i)+1))-1)*(m:ℤ)) - exchanges b m +
            (∑ e,operator G c (exactDegree P j w) e) + CF.suspend (Taylor.internal P false ∘ w) by ring]
    rw [Weight.sign_sum (k:=k) (_ + ∑ e,operator G c (exactDegree P j w) e),
      Weight.sign_sum (k:=k) (eulerMove o (profile j) + _ - _)]
    generalize CF.suspend (Taylor.internal P false ∘ w) = z₀
    have simp_pair (t u v₀ w₀ : k) (z₀ : ℤ) :
        (t * v₀) * (u * w₀) = Weight.χ k z₀ * (t * (u * (v₀*w₀*Weight.χ k z₀))) := by
      conv => rhs; rw [show Weight.χ k z₀ * (t * (u * (v₀*w₀*Weight.χ k z₀))) =
          (Weight.χ k z₀ * Weight.χ k z₀) * ((t * v₀) * (u * w₀)) by ring,Weight.sign_square, one_mul]
    exact simp_pair _ _ _ _ _
  · rename_i h; rw [vanish _ _ _ _ _ _ h,smul_zero,smul_zero]

theorem complete :
    (∑ c : Colour b m I, tensor o P j w v G c) =
      Weight.χ k (CF.suspend (Taylor.internal P false ∘ w)) •
        OrderingSign.framed G P o j w v := by
  simp only [tensor_eq,OrderingSign.framed,smul_sum]

variable (A : Star.Analytic K k)

theorem independent (L : Top b m → Graph b m) (h : ∀ s, edges (L s) = s) :
    (∑ s, ∑ c : Colour b m I, tensor o P j w (A.volumes b m) (L s) c) =
      exhaustive o P j w (A.volumes b m) := by
  unfold exhaustive
  apply sum_congr rfl
  intro s _
  change _ = ∑ c, tensor o P j w (A.volumes b m) (frame s) c
  rw [complete,complete,OrderingSign.framed_eq (L s) P o j w A,h]

#print axioms tensor_eq
#print axioms complete
#print axioms independent
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
