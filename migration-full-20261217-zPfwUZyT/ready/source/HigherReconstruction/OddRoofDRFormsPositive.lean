import HigherReconstruction.HRFormsCompleted
import HigherReconstruction.OddRoofDRLiteralTaylorReadback

/-! Read the actual signed coalgebra Taylor map in the positive target
submodule before any truncation. Project only afterwards, and identify
this literal quotient with the row used at every weight cut. -/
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
variable {P : Palette k I} {W r : ℕ}
variable (T : Series P W) (p : Fin r → ℤ) (hs : Swap T) (h : 0<r)

def positiveRead (x : ∀ i, Full k I W p i) :
    Pos P .even (W:ℤ) ((∑ i, p i)+1) :=
  ⟨readTaylor T p x,
    tail_mono P (show (1:ℤ) ≤ ∑ _i : Fin r, (1:ℤ) by simpa using (show (1:ℤ) ≤ (r:ℤ) by omega))
      (readTaylor_filtered T hs h p (fun _ => 1) x (fun _ => le_rfl) (fun i => (x i).property))⟩

theorem positive_eq_read (x : ∀ i, Full k I W p i) :
    positive T p h x = positiveRead T p hs h x := by
  apply Subtype.ext
  exact (positive_eval T p h x).trans (readTaylor_exact T hs h p x).symm

theorem outCut_read (m : ℕ) (x : ∀ i, Full k I W p i) :
    outCut T p h m x =
      (layer P .even (W:ℤ) ((∑ i, p i)+1) m).mkQ (positiveRead T p hs h x) :=
  congrArg (layer P .even (W:ℤ) ((∑ i, p i)+1) m).mkQ (positive_eq_read T p hs h x)

theorem coded_read (x : ∀ i, Full k I W p i) (m : ℕ) :
    (coded T p h).raw m (fun i => Weight.window k I W (p i+1) m (x i)) =
      (layer P .even (W:ℤ) ((∑ i, p i)+1) m).mkQ (positiveRead T p hs h x) :=
  (coded_original T p h x m).trans (outCut_read T p hs h m x)

#print axioms positiveRead
#print axioms positive_eq_read
#print axioms outCut_read
#print axioms coded_read
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
