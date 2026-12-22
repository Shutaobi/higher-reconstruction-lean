import HigherReconstruction.DiagonalBRTVKoszulOriginalProjectedLetters31

/-! Encode actual original Koszul coefficients at one degree, so that
they may occupy the original m₃ row as well as the already-checked m₂. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarCoderivation
open scoped BigOperators Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 145000

def koszulCoordinateLetters31 (n : ℤ) (v : J I n → k) : Letters k (Sigma (J I)) :=
  ∑ j : J I n, Finsupp.single (⟨n,j⟩ : Sigma (J I)) (v j)

theorem koszulCoordinateLetters_support31 (n : ℤ) (v : J I n → k) :
    ∀ l ∈ (koszulCoordinateLetters31 n v).support, l.1 = n := by
  intro l hl
  by_contra hne
  have hz : koszulCoordinateLetters31 n v l = 0 := by
    let ev : Letters k (Sigma (J I)) →ₗ[k] k := Finsupp.lapply l
    change ev (koszulCoordinateLetters31 n v) = 0
    rw [koszulCoordinateLetters31,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    have ht : l ≠ (⟨n,j⟩ : Sigma (J I)) := fun h => hne (congrArg Sigma.fst h)
    change Finsupp.single (⟨n,j⟩ : Sigma (J I)) (v j) l = 0
    rw [Finsupp.single_eq_of_ne ht]
  exact Finsupp.mem_support_iff.mp hl hz

theorem koszulProjectedLetters_coordinate31 {p q n : ℤ} (e : p+q=n)
    (x : J I p → k) (y : J I q → k) :
    koszulProjectedLetters31 A e x y =
      koszulCoordinateLetters31 n (koszulTransferM231 A e x y) := rfl

theorem koszulCoordinateSum31 (n : ℤ) (v : J I n → k) :
    (∑ j : J I n, v j • (Pi.single j 1 : J I n → k)) = v := by
  funext j
  simp [Pi.single_apply]

theorem koszulWeighCoordinateLetters31 (F : Rows k I (Sigma (J I)))
    (hfirst : ∀ n (j : J I n), into b false n (A.s n (Pi.single j 1)) = F [⟨n,j⟩])
    (n : ℤ) (v : J I n → k) :
    weigh F (BarTriangular.letter (koszulCoordinateLetters31 n v)) =
      into b false n (A.s n v) := by
  calc
    _ = ∑ j : J I n, v j • into b false n (A.s n (Pi.single j 1)) := by
      simp only [koszulCoordinateLetters31,map_sum,letter_single,map_smul,weigh_word,← hfirst]
    _ = into b false n (A.s n (∑ j : J I n, v j • (Pi.single j 1 : J I n → k))) := by
      simp only [map_sum,map_smul]
    _ = _ := by rw [koszulCoordinateSum31]

#print axioms koszulCoordinateLetters_support31
#print axioms koszulProjectedLetters_coordinate31
#print axioms koszulWeighCoordinateLetters31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
