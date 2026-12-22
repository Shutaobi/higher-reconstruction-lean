import HigherReconstruction.OddRoofSlice

/-! The same normalized E₀ Hochschild cochains on one exact slice. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

def exactEvenSliceCarrier31 (d a e : ℤ) : Submodule k (Arrays P) where
  carrier := {f | f ∈ evenC P (d-1) ∧ Slice P false (d-a) a e f}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _,?_⟩
    intro w z hz
    rw [Pi.zero_apply,Finsupp.support_zero] at hz
    exact (Finset.notMem_empty z hz).elim
  add_mem' := fun hf hg => ⟨Submodule.add_mem _ hf.1 hg.1,slice_sum P hf.2 hg.2⟩
  smul_mem' := fun c _ hf => ⟨Submodule.smul_mem _ c hf.1,
    fun w z hz => hf.2 w z (Finsupp.support_smul hz)⟩

theorem exactEvenSliceCarrier_membership31 (d a e : ℤ) (x : Arrays P) :
    x ∈ exactEvenSliceCarrier31 P d a e ↔ x ∈ evenC P (d-1) ∧ Slice P false (d-a) a e x := Iff.rfl

#print axioms exactEvenSliceCarrier_membership31
end HigherReconstruction.OddRoof.Taylor.Prism
