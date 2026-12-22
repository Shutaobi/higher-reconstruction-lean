import Mathlib.AlgebraicGeometry.OpenImmersion

/-! The exact two inverse maps of the given original scheme
identification identify its inverse opens, with the actual
point map. No comparison to the full raw model is presumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}}

theorem nativeActualIso_inv_hom_base (ε : X ≅ Y) (y : Y) :
    ε.hom.base (ε.inv.base y) = y := by
  calc
    _ = (ε.inv ≫ ε.hom).base y := rfl
    _ = (𝟙 Y : Y ⟶ Y).base y := congrArg (fun f : Y ⟶ Y => f.base y) ε.inv_hom_id
    _ = y := rfl

theorem nativeActualIso_inverseOpen_le (ε : X ≅ Y) {W : X.Opens} {U : Y.Opens}
    (h : W ≤ ε.hom ⁻¹ᵁ U) :
    ε.inv ⁻¹ᵁ W ≤ U := by
  intro y hy
  have hY : ε.hom.base (ε.inv.base y) ∈ U := h hy
  rw [nativeActualIso_inv_hom_base] at hY
  exact hY

theorem nativeActualIso_preimage_top (ε : X ≅ Y) :
    ε.hom ⁻¹ᵁ (⊤ : Y.Opens) = (⊤ : X.Opens) := by
  apply le_antisymm le_top
  intro x _
  exact trivial

#print axioms nativeActualIso_inv_hom_base
#print axioms nativeActualIso_inverseOpen_le
#print axioms nativeActualIso_preimage_top
end HigherReconstruction.D5ActualAffine
end
