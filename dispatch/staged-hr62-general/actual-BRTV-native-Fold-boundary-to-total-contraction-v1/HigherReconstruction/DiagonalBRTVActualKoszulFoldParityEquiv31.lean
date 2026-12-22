import HigherReconstruction.DiagonalBRTVActualKoszulFoldOddTotalContraction31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldParityProjectedMap31

/-! The actual Fold total module is the direct product of its two
complementary parity images, with the previously chosen projectors. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I} (A : KoszulBounded31 F)

theorem foldParityProject_crossApply31 :
    (∀ x : foldParityRange31 A 1, foldParityProject31 A 0 x.val = 0) ∧
      (∀ x : foldParityRange31 A 0, foldParityProject31 A 1 x.val = 0) := by
  obtain ⟨h₀,h₁⟩ := foldTotalParity_orthogonal31 A
  constructor
  · intro x
    obtain ⟨z,hz⟩ := x.property
    exact (congrArg (foldParityProject31 A 0) hz).symm.trans (LinearMap.congr_fun h₀ z)
  · intro x
    obtain ⟨z,hz⟩ := x.property
    exact (congrArg (foldParityProject31 A 1) hz).symm.trans (LinearMap.congr_fun h₁ z)

def foldTotalParityEquiv31 :
    foldTotalCarrier31 A ≃ₗ[P k I] (foldParityRange31 A 0 × foldParityRange31 A 1) where
  toFun := fun x => (foldParityRangeProject31 A 0 x, foldParityRangeProject31 A 1 x)
  invFun := fun x => x.1.val+x.2.val
  map_add' := fun x y =>
    Prod.ext ((foldParityRangeProject31 A 0).map_add x y) ((foldParityRangeProject31 A 1).map_add x y)
  map_smul' := fun a x =>
    Prod.ext ((foldParityRangeProject31 A 0).map_smul a x) ((foldParityRangeProject31 A 1).map_smul a x)
  left_inv := fun x => LinearMap.congr_fun (foldParityProject_sum31 A) x
  right_inv := by
    rintro ⟨x,y⟩
    obtain ⟨h₀,h₁⟩ := foldParityProject_crossApply31 A
    apply Prod.ext
    · apply Subtype.ext
      change foldParityProject31 A 0 (x.val+y.val) = x.val
      rw [map_add,foldParityProjection_fixed31 0 x,h₀ y,add_zero]
    · apply Subtype.ext
      change foldParityProject31 A 1 (x.val+y.val) = y.val
      rw [map_add,h₁ x,foldParityProjection_fixed31 1 y,zero_add]

theorem foldTotalParity_curved31 (x : foldTotalCarrier31 A) :
    foldTotalParityEquiv31 A (foldTotalCurved31 A x) =
      (foldParityRangeD31 A 1 0 (by decide) (foldTotalParityEquiv31 A x).2,
        foldParityRangeD31 A 0 1 (by decide) (foldTotalParityEquiv31 A x).1) := by
  apply Prod.ext
  · apply Subtype.ext
    exact LinearMap.congr_fun (foldParityProject_curved31 A 1 0 (by decide)) x
  · apply Subtype.ext
    exact LinearMap.congr_fun (foldParityProject_curved31 A 0 1 (by decide)) x

#print axioms foldParityProject_crossApply31
#print axioms foldTotalParityEquiv31
#print axioms foldTotalParity_curved31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
