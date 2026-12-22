import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBinaryBasisRows31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLetters31
import HigherReconstruction.DiagonalBRTVKoszulOriginalTransferM2UnitRows31

/-! The original binary basis row at one marked vacuum input, read as
a single letter in the existing output. No other unit row is needed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open scoped BigOperators Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "vac" => (Sigma.mk (0 : ℤ) (vacuumColumn I) : Sigma (J I))

theorem originalShortM2Basis_vacuumLeft31 (x : Sigma (J I)) :
    originalShortM2BasisRow31 A vac x = -(Finsupp.single x (1:k)) := by
  rcases x with ⟨q,j⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, q = n+1 := ⟨q-1,by omega⟩
  let x : Sigma (J I) := Sigma.mk (n+1) j
  let e : (0 : ℤ)+(n+1)=n+1 := zero_add (n+1)
  let v : J I (n+1) → k := Pi.single j 1
  have vOff (i : J I (n+1)) (hi : i ≠ j) : v i = 0 := by
    change (Pi.single j (1:k) : J I (n+1) → k) i = 0
    exact Pi.single_eq_of_ne (M := fun _ : J I (n + 1) => k) (i := j) (i' := i) hi (1:k)
  have vDiag : v j = (1:k) := by
    change (Pi.single j (1:k) : J I (n+1) → k) j = (1:k)
    exact Pi.single_eq_same (M := fun _ : J I (n + 1) => k) j (1:k)
  have h₂ : originalShortM2BasisRow31 A vac x =
      koszulCoordinateLetters31 (n+1) (koszulTransferM231 A e (Pi.single (vacuumColumn I) 1) v) :=
    (originalShortM2Basis_read31 A (n:=n) e (vacuumColumn I) j).trans
      (koszulProjectedLetters_coordinate31 A e (Pi.single (vacuumColumn I) 1) v)
  have hh : koszulTransferM231 A e (Pi.single (vacuumColumn I) 1) v = -v :=
    originalTransferM2_leftUnit31 A (n+1) v
  have hslot : koszulCoordinateLetters31 (n+1) (-v) = Finsupp.single x (-(v j)) := by
    rw [koszulCoordinateLetters31]
    change (∑ i : J I (n+1), Finsupp.single (Sigma.mk (n+1) i) ((-v) i)) =
      Finsupp.single (Sigma.mk (n+1) j) ((-v) j)
    apply Finset.sum_eq_single j
    · intro i _ hi
      rw [Pi.neg_apply,vOff i hi,neg_zero,Finsupp.single_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  change originalShortM2BasisRow31 A vac x = -(Finsupp.single x (1:k))
  calc
    _ = koszulCoordinateLetters31 (n+1) (-v) :=
      h₂.trans (congrArg (koszulCoordinateLetters31 (n+1)) hh)
    _ = Finsupp.single x (-1:k) := by
      rw [hslot,vDiag]
    _ = _ := by
      rw [← neg_one_smul k (Finsupp.single x (1:k)),Finsupp.smul_single',mul_one]

#print axioms originalShortM2Basis_vacuumLeft31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
