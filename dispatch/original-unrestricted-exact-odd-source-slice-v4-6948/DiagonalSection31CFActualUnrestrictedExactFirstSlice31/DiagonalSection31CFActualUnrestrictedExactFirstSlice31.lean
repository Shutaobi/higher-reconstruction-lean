import HigherReconstruction.DiagonalSection31CFActualOriginalUnrestrictedFirst31
import HigherReconstruction.DiagonalSection31CFActualExactWeightSourceFromCut31

/-! The exact unrestricted first map on one actual completed Laurent
bidegree. The monomial synthesis and complex labels coincide without
passing through the positive-weight comparison. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge (Geometry)
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.Series (Poly)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]
open scoped BigOperators

omit [CharZero k] [Fintype I] in
theorem printedCFExactKeySliceWeight31 {x : Poly k I} {n a e : ℤ}
    (hx : Grid.FirstKeySlice31 n a e x) (W : ℕ) :
    x ∈ Weight.slice k I W (n+a-1) (-(W:ℤ)*a+e) := by
  intro j hj
  by_contra hn
  obtain ⟨ho,hi,he⟩ := hx j hn
  have hg : Weight.deg j.s j.r = n+a-1 := by
    change Weight.deg j.s j.r+1-Geometry.order j = a at hi
    omega
  have hWj : Weight.wt W j = -(W:ℤ)*a+e := by
    rw [Weight.wt,Weight.convention]
    change (W:ℤ) * (Geometry.order j - 1 - Weight.deg j.s j.r) +
      Geometry.extChange j = _
    rw [ho,hg,he]
    ring
  exact hj ⟨hg,hWj⟩

theorem printedCFActualSignedWeightFirst_slice31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (p n a e c : ℤ) (x : Weight.slice k I W p c)
    (hx : Grid.FirstKeySlice31 n a e x.val) :
    Slice P true n a e (printedCFActualSignedWeightFirst31 A o P hW p c x) := by
  classical
  let S := Weight.exactFirstKeys31 I hW p c
  let T := fun j : Key I => Weight.entry j x.val • printedCFOriginalGridTable31 A o P true [j]
  have term (j : Key I) : Slice P true n a e (T j) := by
    by_cases hj : Weight.entry j x.val = 0
    · change Slice P true n a e (Weight.entry j x.val • printedCFOriginalGridTable31 A o P true [j])
      rw [hj,zero_smul]
      intro w z hz
      rw [Pi.zero_apply,Finsupp.support_zero] at hz
      exact (Finset.notMem_empty z hz).elim
    · obtain ⟨hN,hA,hE⟩ := hx j hj
      have hs := printedCFActualTaylorOddSingletonSlice31 A o P j
      rw [hN,hA,hE] at hs
      have hRow : printedCFOriginalGridTable31 A o P true [j] = printedCFActualTaylorHalf31 A o P [j] :=
        printedCFOriginalGridTable_pos31 A o P true [j] (List.cons_ne_nil _ _)
      change Slice P true n a e (Weight.entry j x.val • printedCFOriginalGridTable31 A o P true [j])
      rw [hRow]
      exact fun w z hz => hs w z (Finsupp.support_smul hz)
  change Slice P true n a e (∑ j ∈ S,T j)
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    intro w z hz
    rw [Pi.zero_apply,Finsupp.support_zero] at hz
    exact (Finset.notMem_empty z hz).elim
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact slice_sum P (term j) ih

def printedCFActualExactFirst31 (A : Star.Analytic K k) (o : Labels I) (P : Palette k I)
    (n a e : ℤ) (x : Poly k I) (hx : Grid.FirstKeySlice31 n a e x) : Arrays P :=
  printedCFActualSignedWeightFirst31 A o P (W:=2) (by decide) (n+a-1) (-(2:ℤ)*a+e)
    ⟨x, printedCFExactKeySliceWeight31 hx 2⟩

theorem printedCFActualExactFirst_slice31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (n a e : ℤ) (x : Poly k I) (hx : Grid.FirstKeySlice31 n a e x) :
    printedCFActualExactFirst31 A o P n a e x hx ∈ plusC P (n+a-1) ∧
      Slice P true n a e (printedCFActualExactFirst31 A o P n a e x hx) ∧
      dAt P .odd (n+a-1) (printedCFActualExactFirst31 A o P n a e x hx) = 0 := by
  let X : Weight.slice k I 2 (n+a-1) (-(2:ℤ)*a+e) := ⟨x,printedCFExactKeySliceWeight31 hx 2⟩
  change printedCFActualSignedWeightFirst31 A o P (W:=2) (by decide) _ _ X ∈ _ ∧
    Slice P true n a e (printedCFActualSignedWeightFirst31 A o P (W:=2) (by decide) _ _ X) ∧
      dAt P .odd (n+a-1) (printedCFActualSignedWeightFirst31 A o P (W:=2) (by decide) _ _ X) = 0
  exact ⟨printedCFActualSignedWeightFirst_mem31 A o P (by decide) _ _ X,
    printedCFActualSignedWeightFirst_slice31 A o P (by decide) _ n a e _ X hx,
    printedCFActualSignedWeightFirst_closed31 A o P (by decide) _ _ X⟩

#print axioms printedCFExactKeySliceWeight31
#print axioms printedCFActualSignedWeightFirst_slice31
#print axioms printedCFActualExactFirst_slice31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
