import HigherReconstruction.HHBarCharHExtCorrect

/-! The actual unsigned-to-periodic coordinate read for the same
closed corrected contraction. The input ring hom of Laurent
coefficients is required to read the degree +2 slot coefficientwise.
The negative wedge correction is the original HExt.corrected one. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalOperators
  DiagonalTower DiagonalOrdinary DiagonalMixed DiagonalExterior DiagonalResidue
open CompletedDiagonalFormal CompletedDiagonalSpecialization
universe u v w
variable {k : Type u} {l : Type v} {I : Type w} [Field k] [Field l] [Fintype I]

theorem actualKoszulPeriodSlotCoefficient21
    (g : P k I →+* P l I) (ψ : Target k I →+* Target l I)
    (hSlot : ∀ z : P k I, ψ (AddMonoidAlgebra.single (1 : ℤ) z) =
      AddMonoidAlgebra.single (1 : ℤ) (g z)) :
    ψ (AddMonoidAlgebra.single (1 : ℤ) (1 : P k I)) =
      AddMonoidAlgebra.single (1 : ℤ) (1 : P l I) := by
  simpa only [map_one] using hSlot 1

theorem actualKoszulCorrectedCoefficient21
    (g : P k I →+* P l I) (ψ : Target k I →+* Target l I)
    (hSlot : ∀ z : P k I, ψ (AddMonoidAlgebra.single (1 : ℤ) z) =
      AddMonoidAlgebra.single (1 : ℤ) (g z))
    (i : I) (a : I → P k I) :
    changeRing I ψ (corrected i a) = corrected i (fun j => g (a j)) := by
  classical
  have c : (fun j => ψ ((-column a) j)) = -column (fun j => g (a j)) := by
    funext j
    simp only [Pi.neg_apply, map_neg, column, hSlot]
  change changeRing I ψ (Residual.take (Target k I) i + wedge (-column a)) =
    Residual.take (Target l I) i + wedge (-column (fun j => g (a j)))
  rw [map_add, change_take, change_wedge, c]

theorem actualKoszulCorrectedCoefficientClosed21
    (g : P k I →+* P l I) (ψ : Target k I →+* Target l I)
    (hSlot : ∀ z : P k I, ψ (AddMonoidAlgebra.single (1 : ℤ) z) =
      AddMonoidAlgebra.single (1 : ℤ) (g z))
    (b : I → P k I) (b' : I → P l I) (i : I) (a : I → P k I)
    (ha : Splits (b i) a) (ha' : Splits (b' i) (fun j => g (a j))) :
    delta (D b) (corrected i a) = 0 ∧
      delta (D b') (changeRing I ψ (corrected i a)) = 0 := by
  classical
  refine ⟨corr_d ha, ?_⟩
  rw [actualKoszulCorrectedCoefficient21 g ψ hSlot]
  exact corr_d ha'

#print axioms actualKoszulPeriodSlotCoefficient21
#print axioms actualKoszulCorrectedCoefficient21
#print axioms actualKoszulCorrectedCoefficientClosed21
end HigherReconstruction.Characteristic.K.HExt
end
