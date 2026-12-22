import HigherReconstruction.PaperJoins.Sec025OriginalCOSHomCoordinates
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-! Reindex the tensor of two installed homogeneous Hom coordinates by
the actual two-letter list on the same marked intermediate object. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable

open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open Characteristic.Unfold
open scoped TensorProduct

variable {A O : Type} (H : Incidence A O) (g : A → ℤ) (i j l : O) (n m : ℤ)

/-- Pair the two labels by the actual underlying list, retaining the fixed
middle object and both homogeneous input degrees in the domain. -/
def originalCOSTwoList21 :
    ({a : HomLabel H i j // labels H g i j a = n - 1} ×
      {b : HomLabel H j l // labels H g j l b = m - 1}) → List A :=
  fun t => [t.1.val.val, t.2.val.val]

private theorem originalCOSTwoList_injective21 :
    Function.Injective (originalCOSTwoList21 H g i j l n m) := by
  intro x y e
  change [x.1.val.val,x.2.val.val] = [y.1.val.val,y.2.val.val] at e
  have e₁ := List.cons.inj e
  have e₂ := List.cons.inj e₁.2
  exact Prod.ext (Subtype.ext (Subtype.ext e₁.1)) (Subtype.ext (Subtype.ext e₂.1))

variable (k : Type) [Field k]

/-- The target is indexed by actual original lists in this fixed chain's
range. It is not the uncolored tensor algebra on all lists. -/
def originalCOSTwoTensor21 :
    ((zeroCode k (labels H g i j)).X n ⊗[k] (zeroCode k (labels H g j l)).X m) ≃ₗ[k]
      (Set.range (originalCOSTwoList21 H g i j l n m) →₀ k) :=
  ((TensorProduct.congr (originalCOSHomCoordinates21 k H g i j n)
    (originalCOSHomCoordinates21 k H g j l m)).trans
    (_root_.finsuppTensorFinsupp' k _ _)).trans
    (Finsupp.domLCongr (Equiv.ofInjective _
      (originalCOSTwoList_injective21 H g i j l n m)))

/-- A homogeneous pure basis tensor reads as a singleton on the original
composable list, whose actual cuts are precisely the marked cut and no cut. -/
theorem originalCOSTwoTensor_single_cut21
    (a : {a : HomLabel H i j // labels H g i j a = n - 1})
    (b : {b : HomLabel H j l // labels H g j l b = m - 1}) (c d : k) :
    originalCOSTwoTensor21 (H := H) (g := g) (i := i) (j := j) (l := l)
        (n := n) (m := m) (k := k)
        (((originalCOSHomCoordinates21 k H g i j n).symm (Finsupp.single a c)) ⊗ₜ[k]
          ((originalCOSHomCoordinates21 k H g j l m).symm (Finsupp.single b d))) =
        Finsupp.single ⟨[a.val.val,b.val.val], ⟨(a,b), rfl⟩⟩ (c * d) ∧
      H.Path i l [a.val.val,b.val.val] ∧
      cuts [a.val.val,b.val.val] =
        [[[a.val.val],[b.val.val]], [[a.val.val,b.val.val]]] := by
  constructor
  · simp only [originalCOSTwoTensor21, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.apply_symm_apply, _root_.finsuppTensorFinsupp'_single_tmul_single,
      Finsupp.domLCongr_single]
    exact congrArg (fun z : Set.range (originalCOSTwoList21 H g i j l n m) =>
      Finsupp.single z (c * d))
      (Equiv.ofInjective_apply (originalCOSTwoList21 H g i j l n m)
        (originalCOSTwoList_injective21 H g i j l n m) (a,b))
  · refine ⟨.cons a.val.property.1 a.val.property.2
      (.cons b.val.property.1 b.val.property.2 (.nil l)), ?_⟩
    rfl

#print axioms originalCOSTwoTensor21
#print axioms originalCOSTwoTensor_single_cut21

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end
