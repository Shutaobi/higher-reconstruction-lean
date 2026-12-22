import HigherReconstruction.DiagonalNormalTaylorTransport
import HigherReconstruction.HHAngularTargetWords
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

theorem scalar_slice (a : ℤ) (n : ℕ) :
    (cutEquiv z M 1 2 (scalarIn hM f hf) a).val n =
        if a = -(n:ℤ) then CF.scalarCells f n else 0 := by
  apply Subtype.ext
  funext m
  rw [cut_scalar]
  by_cases e : a = -(n:ℤ)
  · rw [if_pos e,CF.scalarCells]
    simp only [e,true_and]
    rw [coordU,Algebra.algebraMap_eq_smul_one]
    rfl
  · rw [if_neg e,if_neg (fun h => e h.1)]
    rfl

include z hM hf in
theorem scalar_width (n : ℕ) (w : Fin n → B.S × ℤ) (j : B.S × ℤ)
    (e : Taylor.changeExt B (List.ofFn w) j ≠ -(n:ℤ)) :
    B.basic.repr ((CF.signedSection B 2 (CF.scalarCells f n)).val
      (letterTensor (B.basic ∘ w))) j = 0 := by
  by_contra h
  apply e
  have a := (cutEquiv z M 1 2 (scalarIn hM f hf) (-(n:ℤ))).property.1 n
  rw [scalar_slice,if_pos rfl] at a
  have H := CF.Array.coord_exterior B
    (CF.signedSection_exterior B 2 (CF.scalarCells f n) (-(n:ℤ)) a
      (fun i => B.size (w i).1) (B.basic ∘ w) (fun i => B.evenFrame.order (w i)))
        j (Finsupp.mem_support_iff.mpr h)
  rw [Taylor.changeExt,Taylor.exterior,CF.Array.exterior_ofFn,H,add_sub_cancel_right]

include z hM hf in
theorem scalar_narrow (n : ℕ) (hn : ¬ 3 ≤ n) :
    CF.scalarCells f n = 0 := by
  have a := (cutEquiv z M 1 2 (scalarIn hM f hf) (-(n:ℤ))).property.2 n
  rw [scalar_slice,if_pos rfl] at a
  apply a
  change ¬ 1 ≤ -(M:ℤ) * (2-(n:ℤ)) + -(n:ℤ)
  have q : -(M:ℤ) * (2-(n:ℤ)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
  omega


/-- The slice selected by the actual output coordinate reads the full
first scalar operator; this includes arities 0, 1 and 2, all zero. -/
theorem scalar_read (w : Fin n → B.S × ℤ) (j : B.S × ℤ) :
    B.basic.repr ((CF.signedSection B 2
      ((cutEquiv z M 1 2 (scalarIn hM f hf) (Taylor.changeExt B (List.ofFn w) j)).val n)).val
      (letterTensor (B.basic ∘ w))) j =
      HigherReconstruction.Characteristic.Unfold.lift false B.g B.g 1
        (CF.firstRow B f) (List.ofFn w) j := by
  rw [scalar_slice]
  by_cases b : 3 ≤ n
  · have h := congrArg B.basic.repr (CF.quantization_scalar B f b w)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [h]
    change _ = B.basic.repr ((CF.signedSection B 2 (CF.scalarCells f n)).val
      (letterTensor (B.basic ∘ w))) j
    split
    · rfl
    · rename_i e
      rw [scalar_width B z hM f hf n w j e,map_zero]
      change B.basic.repr (0 : Exterior k I) j = 0
      rw [map_zero,Finsupp.zero_apply]
  · rw [scalar_narrow z hM f hf n b,ite_self,map_zero,CF.first_unit]
    have e : ¬ 3 ≤ ((List.ofFn w).map Prod.fst).length := by
      rw [List.length_map,List.length_ofFn]
      exact b
    rw [CF.firstRow,dif_neg e,map_zero]
    change B.basic.repr (0 : Exterior k I) j = (0 : (B.S × ℤ) →₀ k) j
    rw [map_zero]

#print axioms scalar_read
#print axioms scalar_slice
#print axioms scalar_width
#print axioms scalar_narrow

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
