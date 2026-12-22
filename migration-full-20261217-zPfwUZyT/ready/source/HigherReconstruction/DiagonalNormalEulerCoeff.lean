import HigherReconstruction.DiagonalNormalScalarSlice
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

/-- Reorder the unique Euler slot to the right of all exterior marks. -/
def reorderEuler (j : Weight.Key I) : ℤ :=
  Weight.eta j.s * (Weight.aboveCount z none j.s:ℤ)

omit [Fintype I] [CharZero k] in
theorem reorderEuler_zero (j : Weight.Key I) (h : none ∉ j.s) :
    reorderEuler z j = 0 := by simp [reorderEuler,Weight.eta,h]

omit [Fintype I] [CharZero k] in
theorem reorderEuler_one (j : Weight.Key I) (h : none ∈ j.s) :
    reorderEuler z j = Weight.aboveCount z none j.s := by simp [reorderEuler,Weight.eta,h]

/-- Remove the compensating Laurent factor after evaluation on a divided
generator. Even when the exterior exponents repeat, the Euler exponent
is exactly one or zero. -/
theorem joint_remove (m : Cell I n) (b : ℤ × Finset I) :
    joint z k b * coordU k I (-(m.count none:ℤ)) =
      period k (key m b).r • vector z k b.2 := by
  rw [joint_eq,coordU,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,
      ← mul_smul,periods,add_comm,← sub_eq_add_neg]
  rfl

def eulerTerm (m : Cell I n) (b : ℤ × Finset I) (w : Fin n → B.S × ℤ) :
    (B.S × ℤ) →₀ k :=
  B.basic.repr ((period k (key m b).r • vector z k b.2) *
    CF.average B m.word (letterTensor (B.basic ∘ w)))

theorem euler_width (m : Cell I n) (b : ℤ × Finset I) (w : Fin n → B.S × ℤ)
    (j : B.S × ℤ) (h : Weight.CellLink.α m b ≠ Taylor.changeExt B (List.ofFn w) j) :
    eulerTerm B z m b w j = 0 := by
  by_contra e
  apply h
  have hx : period k (key m b).r • vector z k b.2 ∈ CF.part k I b.2.card := by
    rw [CF.part_nat]
    exact over _ (Weight.CellLink.vector_slot z _)
  have a := CF.average_exterior B m.word (fun i => B.size (w i).1) (B.basic ∘ w)
    (fun i => B.evenFrame.order (w i))
  have H := coord_exterior B (CF.part_product hx a) j (Finsupp.mem_support_iff.mpr e)
  rw [Taylor.changeExt,Taylor.exterior,exterior_ofFn,H,CF.upper_cell,Weight.CellLink.α]
  dsimp only
  ring

theorem euler_coeff (d : ℤ) (x : Poly k I) (m : Cell I n) (b : ℤ × Finset I)
    (w : Fin n → B.S × ℤ) (j : B.S × ℤ) :
    koszulSign k d *
      B.basic.repr ((component z d (Taylor.changeExt B (List.ofFn w) j) x m b • joint z k b *
        coordU k I (-(m.count none:ℤ))) * CF.average B m.word (letterTensor (B.basic ∘ w))) j =
    (Weight.χ k (reorderEuler z (key m b)) * Weight.entry (key m b) x) •
      (eulerTerm B z m b w j) := by
  rw [smul_mul_assoc,smul_mul_assoc,joint_remove,map_smul,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul,component]
  split
  · change Weight.χ k d * ((Weight.χ k (d+reorderEuler z (key m b)) *
      Weight.entry (key m b) x) * eulerTerm B z m b w j) = _
    rw [Weight.sign_sum,← mul_assoc,← mul_assoc,← mul_assoc,Weight.sign_square,one_mul]
  · rename_i h
    rw [zero_mul,mul_zero,euler_width B z m b w j h,mul_zero]

#print axioms reorderEuler_zero
#print axioms reorderEuler_one
#print axioms joint_remove
#print axioms euler_width
#print axioms euler_coeff

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
