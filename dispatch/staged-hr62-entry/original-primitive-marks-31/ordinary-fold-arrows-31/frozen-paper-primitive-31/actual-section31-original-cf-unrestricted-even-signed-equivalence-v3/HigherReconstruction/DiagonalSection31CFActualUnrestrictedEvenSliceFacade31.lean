import HigherReconstruction.DiagonalSection31CFActualUnrestrictedEvenSliceCarrier31

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Array
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

abbrev unrestrictedEvenSlice31 (d a e : ℤ) := exactEvenSliceCarrier31 P d a e

theorem unrestrictedEvenSlice_membership31 (d a e : ℤ) (x : Arrays P) :
    x ∈ unrestrictedEvenSlice31 P d a e ↔ x ∈ evenC P (d-1) ∧
      HigherReconstruction.OddRoof.Taylor.Prism.Slice P false (d-a) a e x :=
  exactEvenSliceCarrier_membership31 P d a e x

#print axioms unrestrictedEvenSlice_membership31
end HigherReconstruction.ContactFormal.HKR.CF.Array
