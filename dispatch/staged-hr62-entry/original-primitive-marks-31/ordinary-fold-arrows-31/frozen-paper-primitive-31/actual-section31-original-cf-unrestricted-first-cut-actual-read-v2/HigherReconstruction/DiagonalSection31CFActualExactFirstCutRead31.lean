import HigherReconstruction.DiagonalSection31CFActualUnrestrictedExactFirstSlice31
import HigherReconstruction.DiagonalSection31CFActualUnrestrictedEvenCutFirstPiece31
import HigherReconstruction.DiagonalSection31CFActualUnrestrictedCutRowsRead31

/-! The same printed arbitrary-weight E₁ first coefficient restricts
to the actual E₀ signed HKR comparison on each literal full cut. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.HKR.CF.Array (evenSliceSigned31)
open HigherReconstruction.ContactFormal.Series (Poly)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]

def printedCFActualExactFirstAtCut31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d a e : ℤ) (x : (Cut.source k I e ({a} : Set ℤ)).X d) : Arrays P :=
  printedCFActualExactFirst31 A o P (d-a) a e (Cut.unrestrictedSourcePoly31 o 2 d a e x).val
    (Cut.unrestrictedSourcePoly_slice31 o 2 d a e x)

theorem printedCFActualExactFirstAtCut_mem31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d a e : ℤ) (x : (Cut.source k I e ({a} : Set ℤ)).X d) :
    printedCFActualExactFirstAtCut31 A o P d a e x ∈ plusC P (d-1) ∧
      Slice P true (d-a) a e (printedCFActualExactFirstAtCut31 A o P d a e x) ∧
      dAt P .odd (d-1) (printedCFActualExactFirstAtCut31 A o P d a e x) = 0 := by
  have h := printedCFActualExactFirst_slice31 A o P (d-a) a e
    (Cut.unrestrictedSourcePoly31 o 2 d a e x).val (Cut.unrestrictedSourcePoly_slice31 o 2 d a e x)
  rw [sub_add_cancel] at h
  exact h

theorem printedCFActualExactFirstAtCut_restrict31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d a e : ℤ) (x : (Cut.source k I e ({a} : Set ℤ)).X d) :
    restrict P (printedCFActualExactFirstAtCut31 A o P d a e x) =
      (evenSliceSigned31 P d a e ((Cut.first P e ({a} : Set ℤ)).app d x)).val := by
  let Q := Cut.unrestrictedSourcePoly31 o 2 d a e x
  let y : Weight.slice k I 2 (d-1) (-(2:ℤ)*a+e) :=
    ⟨Q.val,by
      have h := printedCFExactKeySliceWeight31 (Cut.unrestrictedSourcePoly_slice31 o 2 d a e x) 2
      rw [sub_add_cancel] at h
      exact h⟩
  have hr := printedCFActualSignedWeightFirst_restrict31 A o P (W:=2) (by decide) d (-(2:ℤ)*a+e) y
  have hw :
      restrict P (printedCFActualExactFirstAtCut31 A o P d a e x) =
      restrict P (printedCFActualSignedWeightFirst31 A o P (W:=2) (by decide) (d-1) (-(2:ℤ)*a+e) y) := by
    unfold printedCFActualExactFirstAtCut31 printedCFActualExactFirst31
    let qc : ∀ p : ℤ, Q.val ∈ Weight.slice k I 2 p (-(2:ℤ)*a+e) →
        Arrays P := fun p h => printedCFActualSignedWeightFirst31 A o P (W:=2) (by decide)
          p (-(2:ℤ)*a+e) ⟨Q.val,h⟩
    let u := (d-a)+a-1
    let v := d-1
    have hda : u = v := by dsimp only [u,v]; omega
    have hl : Q.val ∈ Weight.slice k I 2 u (-(2:ℤ)*a+e) :=
      printedCFExactKeySliceWeight31 (Cut.unrestrictedSourcePoly_slice31 o 2 d a e x) 2
    have hr₀ : Q.val ∈ Weight.slice k I 2 v (-(2:ℤ)*a+e) := y.property
    change restrict P (qc u hl) = restrict P (qc v hr₀)
    have glue (i j : ℤ) (eij : i = j)
        (hi : Q.val ∈ Weight.slice k I 2 i (-(2:ℤ)*a+e))
        (hj : Q.val ∈ Weight.slice k I 2 j (-(2:ℤ)*a+e)) : qc i hi = qc j hj := by
      cases eij
      rfl
    exact congrArg (restrict P) (glue u v hda hl hr₀)
  exact hw.trans (hr.trans (Cut.unrestrictedEvenCutFirstPiece31 P o 2 d a e x))

theorem printedCFActualExactFirstAtCut_same_source31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d a e : ℤ) (x : Weight.space k I 2 (d-1) (-(2:ℤ)*a+e))
    (hx : Grid.FirstKeySlice31 (d-a) a e x.val) :
    printedCFActualExactFirstAtCut31 A o P d a e (Cut.unrestrictedCutRows31 o 2 d a e x hx) =
      printedCFActualExactFirst31 A o P (d-a) a e x.val hx := by
  unfold printedCFActualExactFirstAtCut31
  congr 1
  exact congrArg Subtype.val (Cut.unrestrictedCutRows_roundTrip31 o 2 d a e x hx)

#print axioms printedCFActualExactFirstAtCut_mem31
#print axioms printedCFActualExactFirstAtCut_restrict31
#print axioms printedCFActualExactFirstAtCut_same_source31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
