import HigherReconstruction.DiagonalSection31PrintedCFFirstCellLaurentRead31

/-! Join only the actual cells of the already defined signedSection
on a fixed native exterior basis tuple. The exponent coordinates still
vary independently, and the same original normalized input tensor is
used in every term. There is no sum over arities or over exterior changes. -/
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
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
variable (P : Palette k I)

theorem printedCFFirstSignedSectionLaurent31 (d : ℤ)
    (x : cellFunction (regular (evenBar k I)) I n d) (a : Fin n → P.S) :
    Row (Finset.univ : Finset (Fin n))
      (fun e => (signedSection P d x).val (letterTensor (fun i => P.basic (a i,e i)))) := by
  classical
  letI := cellFintype I n
  have rows (s : Finset (Cell I n)) :
      Row (Finset.univ : Finset (Fin n))
        (fun e => ∑ m ∈ s, cellLift P d x m (letterTensor (fun i => P.basic (a i,e i)))) := by
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using
          (Laurent.Row.empty (k:=k) (I:=I) (Finset.univ : Finset (Fin n)))
    | insert m s hm ih =>
        simp only [Finset.sum_insert hm]
        exact (printedCFFirstCellLaurentRow31 P d x m a).add ih
  have href : (fun (e : Fin n → ℤ) =>
      (signedSection P d x).val (letterTensor (fun i => P.basic (a i,e i)))) =
      (fun (e : Fin n → ℤ) =>
        ∑ m : Cell I n, cellLift P d x m (letterTensor (fun i => P.basic (a i,e i)))) := by
    funext e
    change (∑ m : Cell I n, cellLift P d x m) (letterTensor (fun i => P.basic (a i,e i))) = _
    rw [LinearMap.sum_apply]
  rw [href]
  exact rows Finset.univ

#print axioms printedCFFirstSignedSectionLaurent31
end HigherReconstruction.ContactFormal.HKR.CF
