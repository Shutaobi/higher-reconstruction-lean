import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLettersFixedGrade31
import HigherReconstruction.LFFlat

/-! On one grade the actual unary section can be read back by A.p.
The ambient native map need only have the specified unary rows;
nothing about its two-, four- or five-input coefficients is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "X" => (Assemble.dg (HExt.model b false))
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000

theorem originalKoszulFlatF1_letter_injectiveFixedGrade31
    (G : Rows k I (Sigma (J I)))
    (h₁ : ∀ n (j : J I n), into b false n (A.s n (Pi.single j 1)) = G [⟨n,j⟩])
    (n : ℤ) {x y : Letters k (Sigma (J I))}
    (hx : ∀ a ∈ x.support, a.1 = n) (hy : ∀ a ∈ y.support, a.1 = n)
    (he : weigh G (BarTriangular.letter x) = weigh G (BarTriangular.letter y)) :
    x = y := by
  let v : J I n → k := fun j => x ⟨n,j⟩
  let w : J I n → k := fun j => y ⟨n,j⟩
  have bx : koszulCoordinateLetters31 n v = x :=
    originalKoszulCoordinateLetters_reconstruct_fixedGrade31 n x hx
  have byy : koszulCoordinateLetters31 n w = y :=
    originalKoszulCoordinateLetters_reconstruct_fixedGrade31 n y hy
  have eq : into b false n (A.s n v) = into b false n (A.s n w) := by
    calc
      _ = weigh G (BarTriangular.letter (koszulCoordinateLetters31 n v)) :=
        (koszulWeighCoordinateLetters31 A G h₁ n v).symm
      _ = weigh G (BarTriangular.letter (koszulCoordinateLetters31 n w)) := by
        rw [bx,byy,he]
      _ = _ := koszulWeighCoordinateLetters31 A G h₁ n w
  have secEq : A.s n v = A.s n w := into_inj b false n eq
  have coeffEq : v = w := by
    calc
      v = A.p n (A.s n v) := (A.ps n v).symm
      _ = A.p n (A.s n w) := congrArg (⇑(A.p n)) secEq
      _ = w := A.ps n w
  exact bx.symm.trans ((congrArg (koszulCoordinateLetters31 n) coeffEq).trans byy)

theorem originalKoszulNativeF1_letter_injectiveFixedGrade31
    (F : Words k (Sigma (J I)) →ₗ[k] (X).T)
    (h₁ : ∀ n (j : J I n),
      F (word [⟨n,j⟩]) = Assemble.put Z n (A.s n (Pi.single j 1)))
    (n : ℤ) {x y : Letters k (Sigma (J I))}
    (hx : ∀ a ∈ x.support, a.1 = n) (hy : ∀ a ∈ y.support, a.1 = n)
    (he : F (BarTriangular.letter x) = F (BarTriangular.letter y)) :
    x = y := by
  let G : Rows k I (Sigma (J I)) := fun w => Native.flatMap b (F (word w))
  have flatRead : ∀ d (j : J I d), into b false d (A.s d (Pi.single j 1)) = G [⟨d,j⟩] :=
    fun d j => ((congrArg (Native.flatMap b) (h₁ d j)).trans
      (Native.read_put (b:=b) d (A.s d (Pi.single j 1)))).symm
  have fn : (Native.flatMap b).comp F = weigh G := by
    apply HHBarMap.ext_word
    intro w
    rw [LinearMap.comp_apply,weigh_word]
  have fg : ((Native.flatMap b).comp F) (BarTriangular.letter x) =
      ((Native.flatMap b).comp F) (BarTriangular.letter y) :=
    congrArg (Native.flatMap b) he
  rw [fn] at fg
  exact originalKoszulFlatF1_letter_injectiveFixedGrade31 A G flatRead n hx hy fg

#print axioms originalKoszulFlatF1_letter_injectiveFixedGrade31
#print axioms originalKoszulNativeF1_letter_injectiveFixedGrade31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
