import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBinaryBasisRows31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLetters31
import HigherReconstruction.DiagonalBRTVKoszulOriginalTransferM2UnitRows31

/-! The native binary row already indexed by the actual Sigma J letters.
The two signed unit coefficient laws become the corresponding literal
single letters in its existing Finsupp output. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open scoped BigOperators Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "g" => (susp (J I))
local notation "vac" => (⟨0,vacuumColumn I⟩ : Sigma (J I))

private theorem originalCoordinatesOneSlot31 (n : ℤ) (j : J I n)
    (v : J I n → k) (off : ∀ i, i ≠ j → v i = 0) :
    koszulCoordinateLetters31 n v = Finsupp.single (⟨n,j⟩ : Sigma (J I)) (v j) := by
  rw [koszulCoordinateLetters31]
  apply Finset.sum_eq_single j
  · intro i _ hi
    rw [off i hi,Finsupp.single_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

theorem originalShortM2Basis_vacuumLeft31 (x : Sigma (J I)) :
    originalShortM2BasisRow31 A vac x = -(Finsupp.single x (1:k)) := by
  rcases x with ⟨q,j⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, q = n+1 := ⟨q-1,by omega⟩
  rw [originalShortM2Basis_read31 A (zero_add (n+1)) (vacuumColumn I) j,
    koszulProjectedLetters_coordinate31 A (zero_add (n+1)),
    originalTransferM2_leftUnit31 A (n+1) (Pi.single j 1)]
  have off (i : J I (n+1)) (hi : i ≠ j) :
      (-(Pi.single j (1:k) : J I (n+1) → k)) i = 0 := by
    rw [Pi.neg_apply,Pi.single_eq_of_ne hi,neg_zero]
  rw [originalCoordinatesOneSlot31 (n+1) j _ off,Pi.neg_apply,Pi.single_eq_same,
    ← neg_one_smul k (Finsupp.single (⟨n+1,j⟩ : Sigma (J I)) (1:k)),
    Finsupp.smul_single',mul_one]

theorem originalShortM2Basis_vacuumRight31 (x : Sigma (J I)) :
    originalShortM2BasisRow31 A x vac = koszulSign k (g x) • Finsupp.single x 1 := by
  rcases x with ⟨q,j⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, q = n+1 := ⟨q-1,by omega⟩
  rw [originalShortM2Basis_read31 A (add_zero (n+1)) j (vacuumColumn I),
    koszulProjectedLetters_coordinate31 A (add_zero (n+1)),
    originalTransferM2_rightUnit31 A (n+1) (Pi.single j 1)]
  let c : k := koszulSign k ((n+1)-1)
  change koszulCoordinateLetters31 (n+1) (c • (Pi.single j (1:k) : J I (n+1) → k)) =
    c • Finsupp.single (⟨n+1,j⟩ : Sigma (J I)) 1
  have off (i : J I (n+1)) (hi : i ≠ j) :
      (c • (Pi.single j (1:k) : J I (n+1) → k)) i = 0 := by
    rw [Pi.smul_apply,Pi.single_eq_of_ne hi,smul_zero]
  rw [originalCoordinatesOneSlot31 (n+1) j _ off,Pi.smul_apply,Pi.single_eq_same,
    Finsupp.smul_single']

#print axioms originalShortM2Basis_vacuumLeft31
#print axioms originalShortM2Basis_vacuumRight31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
