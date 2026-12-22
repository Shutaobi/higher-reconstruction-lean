import HigherReconstruction.DiagonalSection31CFActualEvenSliceParity31

/-! The unrestricted odd branch at an odd character is contracted
in the original normalized complex, with the exact primitive one
arity lower. No weight cutoff and no fixed-cochain assumption. -/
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

variable [CharZero k]

theorem oddAntiSlice_totalH_primitive31 {p n a e : ℤ} {f : Arrays P}
    (hf : f ∈ oddC P p) (hs : Slice P true n a e f)
    (hc : δ (d P) p f = 0) (ho : ¬ Even (a-e)) :
    totalH P p f ∈ oddC P (p-1) ∧ Slice P true (n-1) a e (totalH P p f) ∧
      δ (d P) (p-1) (totalH P p f) = f := by
  refine ⟨totalH_mem P hf, slice_totalH P hs p,?_⟩
  have hπ : restrict P f = 0 := evenSlice_eq_zero_of_odd_diff31 P (slice_restrict P hs) ho
  have h := total_homotopy P hf
  rw [hc,map_zero,add_zero,hπ,map_zero,sub_zero] at h
  exact h

#print axioms oddAntiSlice_totalH_primitive31
end Prism
end Taylor
end HigherReconstruction.OddRoof
