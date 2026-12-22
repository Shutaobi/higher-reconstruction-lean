import HigherReconstruction.DiagonalSection31ActualOddShiftDownstairs31
import HigherReconstruction.OddRoofDilate

/-! Original strict odd unary coefficients preserve the individual
period label and the exterior degree. These are stronger invariances
than preservation of the total weight alone. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof (place place_single forget_place finiteLinear finite_degree)
variable {k I J : Type*} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (oddWeights k I) (oddWeights k J))
variable (P : Palette k I) (R : Palette k J)

theorem actualOddStrictSlotForget31 (a : P.S) (n : ℤ) :
    forget (up L P R (Finsupp.single (a,n) 1)) =
      ((lambda L)^n).val • finiteLinear (downstairs L) P R (Finsupp.single a 1) := by
  rw [← place_single,actualOddShiftDownstairs31,map_smul,forget_place]

theorem actualOddStrictSlotSupport31 (a : E P) (b : E R)
    (h : b ∈ (up L P R (Finsupp.single a 1)).support) :
    b.2 = a.2 ∧ R.g b.1 = P.g a.1 := by
  classical
  rcases a with ⟨a,n⟩
  rw [← place_single,actualOddShiftDownstairs31] at h
  have h' := Finsupp.support_smul h
  rw [place,Finsupp.lmapDomain_apply] at h'
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h')
  exact ⟨rfl,finite_degree (downstairs L) P R a c hc⟩

#print axioms actualOddStrictSlotForget31
#print axioms actualOddStrictSlotSupport31
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
