import HigherReconstruction.LQProof
import Mathlib.LinearAlgebra.Finsupp.Supported

/-! A single *original* colored Hom block.  No basis choice, correction of
the first functor map, external COS hypothesis, or tensor-word equivalence. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable

open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open Characteristic.Unfold

variable (k : Type) [Field k] {A O : Type}

/-- The degree-n cochain of the actual j-to-i Hom, in the degree-(n-1)
suspended labels of that same endpoint pair. -/
def originalCOSHomCoordinates21 (H : Incidence A O) (g : A → ℤ) (i j : O) (n : ℤ) :
    (zeroCode k (labels H g i j)).X n ≃ₗ[k]
      ({a : HomLabel H i j // labels H g i j a = n - 1} →₀ k) :=
  Finsupp.supportedEquivFinsupp (M := k) (R := k)
    {a : HomLabel H i j | labels H g i j a = n - 1}

/-- Reading a homogeneous coordinate does not change its coefficient. -/
theorem originalCOSHomCoordinates21_apply (H : Incidence A O) (g : A → ℤ)
    (i j : O) (n : ℤ) (v : (zeroCode k (labels H g i j)).X n)
    (a : {b : HomLabel H i j // labels H g i j b = n - 1}) :
    originalCOSHomCoordinates21 k H g i j n v a = v.val a.val := rfl

/-- The existing marked unitCell is the actual unit-label singleton in this
coordinate system, not merely homologous to it. -/
theorem originalCOSHomCoordinates21_unit {H : Incidence A O} {g : A → ℤ}
    {u : O → A} {m : Ops k A} (w : Objectwise H g u m) (i : O) :
    originalCOSHomCoordinates21 k H g i i 0
        (unitCell _ (w.corner_unit i) (w.corner_unit_degree i)) =
      Finsupp.single ⟨w.corner_unit i, by simpa only [zero_sub] using w.corner_unit_degree i⟩ (1 : k) := by
  apply (originalCOSHomCoordinates21 k H g i i 0).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  exact (Finsupp.supportedEquivFinsupp_symm_single (R := k)
    {a : HomLabel H i i | labels H g i i a = (0 : ℤ) - 1}
    ⟨w.corner_unit i, by simpa only [zero_sub] using w.corner_unit_degree i⟩ (1 : k)).symm

#print axioms originalCOSHomCoordinates21
#print axioms originalCOSHomCoordinates21_apply
#print axioms originalCOSHomCoordinates21_unit

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end
