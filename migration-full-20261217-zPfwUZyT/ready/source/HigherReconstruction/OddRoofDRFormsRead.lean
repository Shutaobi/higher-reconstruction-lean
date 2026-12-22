import HigherReconstruction.HRFormsSelected
import HigherReconstruction.OddRoofDRLiteralTaylorTails

/-! Filtered forms extension of the *same* signed invariant tensor map.
Indices r (positive number of inputs) and n (simplex dimension) are
independent, and all individual positive input weights are retained. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open Collector.TargetInvariant.SumLength
open scoped TensorProduct
set_option Elab.async false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 135000

variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]
variable {P : Palette k I} {W n r : ℕ}
variable (T : Series P W) (p e rate : Fin r → ℤ) (hr : ∀ i, 1 ≤ rate i)

theorem readTaylor_rate (hs : Swap T) (h : 0<r) (x : ∀ i, Piece k I W p rate i) :
    readTaylor T p (fun i => liftToOne (p:=p i) (hr i) (x i)) = eval T (words p rate x) :=
  readTaylor_exact T hs h p (fun i => liftToOne (p:=p i) (hr i) (x i))

theorem read_pure_taylor (hs : Swap T) (h : 0<r)
    (x : ∀ i, Piece k I W p rate i) (a : ∀ i, piece k n (e i)) :
    readRow T p e rate hr n (PiTensorProduct.tprod k x ⊗ₜ[k] PiTensorProduct.tprod k a) =
      HRForms.atom p e (readTaylor T p (fun i => liftToOne (p:=p i) (hr i) (x i)))
        (fun i => (a i).val) := by
  rw [read_pure,readTaylor_rate T p rate hr hs h x]

#print axioms readTaylor_rate
#print axioms read_pure_taylor
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
