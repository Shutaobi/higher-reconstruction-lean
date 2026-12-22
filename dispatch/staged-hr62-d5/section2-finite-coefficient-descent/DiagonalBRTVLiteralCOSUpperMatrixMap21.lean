import HigherReconstruction.DiagonalBRTVLiteralCOSUpperMatrixLeibniz21
import Mathlib.Tactic.FinCases

/-! Entrywise extension on the same literal upper triangular matrix
model, induced by the pinned AlgHom.mapMatrix. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift

section Ext
variable (k : Type) [Field k] (R : Type*) [Ring R] [Algebra k R]

theorem cosUpperEntry_ext21 (X Y : CosUpper21 k R)
    (h₀₀ : cosUpperLeft21 k R X = cosUpperLeft21 k R Y)
    (h₀₁ : cosUpperOff21 k R X = cosUpperOff21 k R Y)
    (h₁₁ : cosUpperRight21 k R X = cosUpperRight21 k R Y) : X = Y := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact h₀₀
  · exact h₀₁
  · have hX : X.val 1 0 = 0 := X.property
    have hY : Y.val 1 0 = 0 := Y.property
    exact hX.trans hY.symm
  · exact h₁₁

theorem cosUpperMk_zero21 : cosUpperMk21 k R 0 0 0 = 0 :=
  cosUpperEntry_ext21 k R _ _ rfl rfl rfl

theorem cosUpperMk_one21 : cosUpperMk21 k R 1 0 1 = 1 :=
  cosUpperEntry_ext21 k R _ _ rfl rfl rfl

end Ext

section Map
variable {k : Type} [Field k] {R S : Type*} [Ring R] [Ring S] [Algebra k R] [Algebra k S]

def cosUpperMap21 (f : R →ₐ[k] S) : CosUpper21 k R →ₐ[k] CosUpper21 k S := by
  let F : Matrix (Fin 2) (Fin 2) R →ₐ[k] Matrix (Fin 2) (Fin 2) S := f.mapMatrix
  exact (F.comp (cosUpperAlg21 k R).val).codRestrict (cosUpperAlg21 k S) (by
    intro X
    change f (X.val 1 0) = 0
    have h : X.val 1 0 = 0 := X.property
    rw [h,map_zero])

theorem cosUpperMap_val21 (f : R →ₐ[k] S) (X : CosUpper21 k R) (i j : Fin 2) :
    (cosUpperMap21 f X).val i j = f (X.val i j) := rfl

theorem cosUpperMap_mk21 (f : R →ₐ[k] S) (x d y : R) :
    cosUpperMap21 f (cosUpperMk21 k R x d y) = cosUpperMk21 k S (f x) (f d) (f y) :=
  cosUpperEntry_ext21 k S _ _ rfl rfl rfl

end Map

#print axioms cosUpperEntry_ext21
#print axioms cosUpperMk_zero21
#print axioms cosUpperMk_one21
#print axioms cosUpperMap21
#print axioms cosUpperMap_mk21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
