import HigherReconstruction.DiagonalSection31CFFirstActualFixedWordFiniteCoeff31
import HigherReconstruction.DiagonalSection31CFFirstActualWrongEvenGrade31

/-! Exclude the wrong degree on the actual finite symbol column.
The column is chosen only from the unique original signedSection read;
its coefficient vanishes by the genuine even first coefficient on the
whole integral grid, not by a hypothesis about a supplied polynomial. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.ContactFormal
open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
variable (B : Palette k I)

def printedCFFirstActualSectorColumn31 (z : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) (a : Fin n → B.S) (b : B.S) :
    PrintedCFFirstFiniteColumn31 B (Fin n) :=
  Classical.choose (printedCFFirstActualFixedWordFiniteCoeff31 B z W d x a b).exists

theorem printedCFFirstActualSectorColumnWrongGrade31 (z : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) (a : Fin n → B.S) (b : B.S) (t : ℤ)
    (hn : B.g b + 2*t ≠ degree B.g (List.ofFn a) + (d-1)) :
    printedCFFirstActualSectorColumn31 B z W d x a b (b,t) = 0 := by
  let F := printedCFFirstActualSectorColumn31 B z W d x a b
  have hread (e : Fin n → ℤ) :
      actualFirst B z W (d-1) x.val (List.ofFn (fun i => (a i,e i)))
        (b,t+degreeSum Finset.univ e) =
      koszulSign k d * atZ e (F (b,t)) :=
    (Classical.choose_spec
      (printedCFFirstActualFixedWordFiniteCoeff31 B z W d x a b).exists).2 e t
  have hs : koszulSign k d ≠ 0 := by
    unfold koszulSign
    split <;> simp
  change F (b,t) = 0
  apply nat_grid
  intro u
  let e : Fin n → ℤ := fun i => (u i:ℤ)
  have hz := printedCFFirstActualWrongEvenGrade31 B z W d x a e b t hn
  have hprod : koszulSign k d * atZ e (F (b,t)) = 0 := (hread e).symm.trans hz
  exact (mul_eq_zero.mp hprod).resolve_left hs

#print axioms printedCFFirstActualSectorColumnWrongGrade31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
