import HigherReconstruction.DiagonalSection31CFActualUnrestrictedEvenCutSupport31
import HigherReconstruction.OddRoofSlice

/-! The exact original even normalized cochains in one internal,
exterior and arity slice. No new cochain model is introduced. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Array
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

def unrestrictedEvenSlice31 (d a e : ℤ) : Submodule k (Arrays P) :=
  (evenC P (d-1)) ⊓ {
    carrier := {f | HigherReconstruction.OddRoof.Taylor.Prism.Slice P false (d-a) a e f}
    zero_mem' := by
      intro w z hz
      rw [Pi.zero_apply,Finsupp.support_zero] at hz
      exact (Finset.notMem_empty z hz).elim
    add_mem' := fun h₁ h₂ => slice_sum P h₁ h₂
    smul_mem' := fun _ hf w z hz => hf w z (Finsupp.support_smul hz) }

theorem unrestrictedEvenSlice_membership31 (d a e : ℤ) (x : Arrays P) :
    x ∈ unrestrictedEvenSlice31 P d a e ↔ x ∈ evenC P (d-1) ∧
      HigherReconstruction.OddRoof.Taylor.Prism.Slice P false (d-a) a e x := Iff.rfl

#print axioms unrestrictedEvenSlice_membership31
end HigherReconstruction.ContactFormal.HKR.CF.Array
