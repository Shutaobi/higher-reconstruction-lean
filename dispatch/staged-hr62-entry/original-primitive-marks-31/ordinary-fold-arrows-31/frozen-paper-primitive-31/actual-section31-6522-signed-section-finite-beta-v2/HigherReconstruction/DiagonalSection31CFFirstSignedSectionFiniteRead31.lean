import HigherReconstruction.DiagonalSection31CFFirstSignedSectionLaurent31
import HigherReconstruction.DiagonalSection31CFFirstLawFiniteColumn31

/-! The unique finite column read at an original normalized CF basis input
of fixed arity and in one fixed cell component. We remove only the common
input period. This does not identify components with different exterior
changes, or assert any odd differential identity. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open Laurent
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
variable (P : Palette k I)

theorem printedCFFirstSignedSectionFiniteRead31 (d : ℤ)
    (x : cellFunction (regular (evenBar k I)) I n d) (a : Fin n → P.S) :
    ∃! F : PrintedCFFirstFiniteColumn31 P (Fin n), ∀ e : Fin n → ℤ,
      printedCFFirstFiniteEval31 P (fun i => (e i:k)) F =
        P.basic.repr (period k (-degreeSum Finset.univ e) •
          (signedSection P d x).val (letterTensor (fun i => P.basic (a i,e i)))) := by
  obtain ⟨g,hg,hr⟩ := printedCFFirstSignedSectionLaurent31 P d x a
  obtain ⟨F,hF⟩ := printedCFFirstLawFiniteColumn31 P hg
  have hread (e : Fin n → ℤ) :
      printedCFFirstFiniteEval31 P (fun i => (e i:k)) F =
        P.basic.repr (period k (-degreeSum Finset.univ e) •
          (signedSection P d x).val (letterTensor (fun i => P.basic (a i,e i)))) := by
    have he : (signedSection P d x).val (letterTensor (fun i => P.basic (a i,e i))) =
        period k (degreeSum Finset.univ e) • g e := hr e
    rw [he,undo]
    exact hF e
  refine ⟨F,hread,?_⟩
  intro G hG
  exact printedCFFirstFiniteColumn_unique31 P G F (fun e => (hG e).trans (hread e).symm)

#print axioms printedCFFirstSignedSectionFiniteRead31
end HigherReconstruction.ContactFormal.HKR.CF
