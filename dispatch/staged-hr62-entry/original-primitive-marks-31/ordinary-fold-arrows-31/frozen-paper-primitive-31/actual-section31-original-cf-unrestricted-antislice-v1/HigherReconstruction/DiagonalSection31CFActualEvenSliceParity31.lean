import HigherReconstruction.OddRoofSlice

/-! The true even Hochschild coefficient character; this is an
unfiltered calculation on every original E₀ word (including length zero). -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

theorem evenChange_character31 (w : List (E P)) (z : E P) :
    changeInt P false w z - changeExt P w z = 2 * (z.2 - degree chargeQ w) := by
  have hs : degree (internal P false) w = degree (exterior P) w + 2 * degree chargeQ w := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      change internal P false x + degree (internal P false) w =
        (exterior P x + degree (exterior P) w) + 2 * (x.2 + degree chargeQ w)
      rw [ih,internal,wt,step,Palette.g,exterior]
      omega
  rw [changeInt,changeExt,hs,internal,wt,step,Palette.g,exterior]
  ring

theorem evenSlice_eq_zero_of_odd_diff31 {n a e : ℤ} {f : Arrays P}
    (hf : Slice P false n a e f) (ho : ¬ Even (a-e)) : f = 0 := by
  funext w
  apply Finsupp.ext
  intro z
  change f w z = 0
  by_contra hn
  obtain ⟨_,ha,he⟩ := hf w z (Finsupp.mem_support_iff.mpr hn)
  apply ho
  rw [← ha,← he,evenChange_character31 P w z]
  exact ⟨z.2 - degree chargeQ w,by omega⟩

#print axioms evenChange_character31
#print axioms evenSlice_eq_zero_of_odd_diff31
end Prism
end Taylor
end HigherReconstruction.OddRoof
