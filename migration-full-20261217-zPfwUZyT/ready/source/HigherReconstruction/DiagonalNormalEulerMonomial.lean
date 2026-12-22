import HigherReconstruction.DiagonalNormalKeyAtom
import HigherReconstruction.DiagonalNormalEulerExpand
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

theorem contribution_diff {N : ℕ} (l : Cell I N) (c : ℤ × Finset I)
    (m : Cell I n) (b : ℤ × Finset I) (w : Fin n → B.S × ℤ)
    (ne : key m b ≠ key l c) (t : k) :
    contribution B z (keyAtom (key l c) t) m b w = 0 := by
  rw [contribution,entry_keyAtom,if_neg ne,mul_zero,zero_smul]

theorem firstSum_single (m : Cell I n) (b : ℤ × Finset I) (t : k)
    (h : Weight.deg (key m b).s (key m b).r = d-1)
    (w : Fin n → B.S × ℤ) :
    firstSum B z d (keyAtom (key m b) t) w =
      (Weight.χ k (reorderEuler z (key m b)) * t) • eulerTerm B z m b w := by
  classical
  letI := cellFintype I n
  rw [firstSum,Finset.sum_eq_single_of_mem m (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem b.2 (Finset.mem_univ _)]
  · rw [key_total m b h,contribution,entry_keyAtom,if_pos rfl]
  · intro T _ ne
    apply contribution_diff
    exact fun e => ne (congrArg Prod.snd (key_injective e).2)
  · intro l _ ne
    apply Finset.sum_eq_zero
    intro T _
    apply contribution_diff
    exact fun e => ne (key_injective e).1

theorem firstSum_other {N : ℕ} (l : Cell I N) (b : ℤ × Finset I) (t : k)
    (ne : n ≠ N) (w : Fin n → B.S × ℤ) :
    firstSum B z d (keyAtom (key l b) t) w = 0 := by
  letI := cellFintype I n
  rw [firstSum]
  apply Finset.sum_eq_zero
  intro m _
  apply Finset.sum_eq_zero
  intro T _
  apply contribution_diff
  intro e
  have a := Weight.CellLink.key_arity m (basisKey (d+(m.count none:ℤ)) T)
  rw [e,Weight.CellLink.key_arity] at a
  exact ne (by omega)

#print axioms firstSum_single
#print axioms firstSum_other

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
