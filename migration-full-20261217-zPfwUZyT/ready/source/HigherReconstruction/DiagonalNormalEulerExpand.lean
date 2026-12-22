import HigherReconstruction.DiagonalNormalEulerCoeff
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

open Small HigherReconstruction.DiagonalTower
namespace Cut
variable {α : ℤ} {s : Set ℤ}

open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal

open HigherReconstruction.ContactFormal.Series (Poly)
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.OddRoof.DiscChart.Weight.CellLink (cutEquiv)
variable (B : Palette k I) (z : Labels I) (W : ℕ) (U : ℤ → Poly k I → Arrays B)

open HigherReconstruction.OddRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.DiscChart.Weight.CellLink (cut_scalar scalarIn)
variable {M : ℕ} (hM : 3 < M) (f : MvPowerSeries I k)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open CF.Array

open Weight.CellLink (joint joint_eq basisKey component orient key vector)

def contribution (x : Poly k I) (m : Cell I n) (b : ℤ × Finset I) (w : Fin n → B.S × ℤ) :
    (B.S × ℤ) →₀ k :=
  (Weight.χ k (reorderEuler z (key m b)) * Weight.entry (key m b) x) • eulerTerm B z m b w

/-- Finite row in the original exterior and Euler coordinates. The
Laurent exponent is selected (not summed) at each exterior subset. -/
def firstSum (d : ℤ) (x : Poly k I) (w : Fin n → B.S × ℤ) : (B.S × ℤ) →₀ k :=
  letI := cellFintype I n
  ∑ m : Cell I n, ∑ T : Finset I, contribution B z x m (basisKey (d+(m.count none:ℤ)) T) w

theorem first_expand (x : Weight.space k I W (d-1) r) (w : Fin n → B.S × ℤ) (j : B.S × ℤ) :
    koszulSign k d * B.basic.repr
        ((CF.signedSection B d ((cutEquiv z W r d x (Taylor.changeExt B (List.ofFn w) j)).val n)).val
          (letterTensor (B.basic ∘ w))) j =
    firstSum B z d x.val w j := by
  letI := cellFintype I n
  let a := Taylor.changeExt B (List.ofFn w) j
  change koszulSign k d * B.basic.repr
    ((∑ m : Cell I n, CF.cellLift B d ((cutEquiv z W r d x a).val n) m)
      (letterTensor (B.basic ∘ w))) j = _
  rw [LinearMap.sum_apply,map_sum,Finsupp.finset_sum_apply,Finset.mul_sum,firstSum,
    Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [CF.cellLift,CF.termWith_apply,Weight.CellLink.cut_read]
  change koszulSign k d * B.basic.repr
    ((Weight.CellLink.synth z (d+(m.count none:ℤ)) (component z d a x.val m) *
      coordU k I (-(m.count none:ℤ))) * CF.average B m.word (letterTensor (B.basic ∘ w))) j = _
  rw [Weight.CellLink.synth,Finset.sum_mul,Finset.sum_mul,map_sum,
    Finsupp.finset_sum_apply,Finset.mul_sum,Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [contribution,Finsupp.smul_apply]
  exact euler_coeff B z d x.val m (basisKey (d+(m.count none:ℤ)) T) w j

#print axioms first_expand

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
