import HigherReconstruction.DiagonalSection31CFFirstSignedSectionFiniteRead31
import HigherReconstruction.DiagonalSection31CFFirstFixedSectorSign31
import HigherReconstruction.DiagonalSection31CFFirstNativeCoeffShiftRecovery31

/-! On one fixed ordered exterior basis tuple and one output sector,
read the actual first Taylor coefficient from the same unique
signedSection finite column. The shift is restored on the original
basis, and the suspension sign is attached exactly once. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.ContactFormal
open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.OddRoof.DiscChart.Weight.CellLink (cutEquiv)
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
variable (B : Palette k I)

theorem printedCFFirstActualFixedWordFiniteCoeff31 (z : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) (a : Fin n → B.S) (b : B.S) :
    let A := (cutEquiv z W 1 d x (printedCFFirstFixedExt31 B a b)).val n
    ∃! F : PrintedCFFirstFiniteColumn31 B (Fin n),
      (∀ e : Fin n → ℤ, printedCFFirstFiniteEval31 B (fun i => (e i:k)) F =
        B.basic.repr (period k (-degreeSum Finset.univ e) •
          (CF.signedSection B d A).val (letterTensor (fun i => B.basic (a i,e i))))) ∧
      ∀ (e : Fin n → ℤ) (t : ℤ),
        actualFirst B z W (d-1) x.val (List.ofFn (fun i => (a i,e i)))
          (b,t+degreeSum Finset.univ e) =
        koszulSign k d * MvPolynomial.eval (fun i => (e i:k)) (F (b,t)) := by
  intro A
  obtain ⟨F,hF,hu⟩ := CF.printedCFFirstSignedSectionFiniteRead31 B d A a
  refine ⟨F,⟨hF,?_⟩,?_⟩
  · intro e t
    let V : Exterior k I :=
      (CF.signedSection B d A).val (letterTensor (fun i => B.basic (a i,e i)))
    have hraw : printedCFFirstFiniteEval31 B (fun i => (e i:k)) F (b,t) =
        B.basic.repr (period k (-degreeSum Finset.univ e) • V) (b,t) :=
      congrArg (fun q : (B.S × ℤ) →₀ k => q (b,t)) (hF e)
    have hcoeff : MvPolynomial.eval (fun i => (e i:k)) (F (b,t)) =
        B.basic.repr V (b,t+degreeSum Finset.univ e) :=
      (printedCFFirstFiniteEval_at31 B (fun i => (e i:k)) F (b,t)).symm.trans
        (hraw.trans (printedCFFirstNativeCoeffShiftRecovery31 B e V (b,t)))
    exact (printedCFFirstActualAtFixedSector31 B z W d x a e b
      (t+degreeSum Finset.univ e)).trans
      (congrArg (fun q : k => koszulSign k d * q) hcoeff.symm)
  · intro G hG
    exact hu G hG.1

#print axioms printedCFFirstActualFixedWordFiniteCoeff31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
