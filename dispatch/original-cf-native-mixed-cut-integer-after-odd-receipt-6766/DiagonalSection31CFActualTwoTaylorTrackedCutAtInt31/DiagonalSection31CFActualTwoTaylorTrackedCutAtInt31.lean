import HigherReconstruction.DiagonalSection31CFActualTwoTaylorTrackedCutOddAt31
import HigherReconstruction.DiagonalSection31CFActualTwoTaylorNativeCutOnEven31
import HigherReconstruction.DiagonalSection31CFActualDoubleOutputCoeff31
import HigherReconstruction.DiagonalSection31CFActualTrackHalfMatchOnInteger31
import HigherReconstruction.DiagonalSection31CFActualTwoRowSignedOrderedCut31
import HigherReconstruction.HHAngularGraphPureMotion

/-! On the integer grid the precise candidate mixed-cut polynomial is
the original signed EVEN cut, at its old output letter. The two offset
origins (absolute ground periods versus the wave's track moves) are
identified explicitly. This is a genuine cut equality, not deduced by
comparing two cut SUMS or by assuming the Stokes equation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators





open scoped BigOperators


theorem printedCFTwoTaylorTrackedCutAtInt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a b c d : Key I)
    (l m r : List (Track J (E P))) (u : Var J) (v : P.S) (t : ℤ) :
    let W := l ++ (m ++ r)
    printedCFTwoTaylorSignedCut31 A o P a b c d l m r u
      (v,t+(W.map (fun z => z.1.2)).sum+MvPolynomial.eval u (tally W)) =
      MvPolynomial.eval (fun p => (u p:k))
        (printedCFTwoTaylorTrackedCutPolynomial31 A o P a b c d l m r v t) := by
  intro W
  let le := l.map (readG u)
  let me := m.map (readG u)
  let re := r.map (readG u)
  let lo := twiceInput le
  let mo := twiceInput me
  let ro := twiceInput re
  let We := le ++ (me ++ re)
  let x : E P := (v,t+(W.map (fun z => z.1.2)).sum+MvPolynomial.eval u (tally W))
  have hWe : We = W.map (readG u) := by simp only [We,W,le,me,re,List.map_append]
  have he : (We.map Prod.snd).sum =
      (W.map (fun z => z.1.2)).sum+MvPolynomial.eval u (tally W) := by
    rw [hWe,word_shift W u]
    simp only [List.map_map,Function.comp_def]
  have hDouble : twiceInput We = lo ++ (mo ++ ro) := by
    simp only [We,lo,mo,ro,twiceInput,List.map_append]
  have hSign : koszulSign k (cross true P.g (lo ++ (mo ++ ro))) = 1 := by
    rw [← hDouble]
    exact twice_sign P.g We
  have hTarget : (v,2*t+charge true (lo ++ (mo ++ ro))) = (x.1,2*x.2) := by
    apply Prod.ext
    · rfl
    · rw [← hDouble,printedCFTwiceGroundCharge31,he]
      dsimp only [x]
      ring
  have hOdd := printedCFTwoTaylorTrackedCutOddAt31 A o P a b c d l m r lo mo ro (fun p => (u p:k))
    (printedCFTrackHalfMatch_onInteger31 P u l) (printedCFTrackHalfMatch_onInteger31 P u m)
    (printedCFTrackHalfMatch_onInteger31 P u r) v t
  dsimp only at hOdd
  rw [hSign,one_mul,hTarget] at hOdd
  have hCut := printedCFTwoTaylorNativeCutOnEven31 A o P a b c d le me re
  have hAt : koszulSign k (Grid.index [c,d] * degree (wt true P.g) lo) *
      (Finsupp.linearCombination k (fun z => printedCFTwoTaylorHalf31 A o P a b (lo ++ z::ro))
        (printedCFTwoTaylorHalf31 A o P c d mo)) (x.1,2*x.2) =
      HigherReconstruction.Characteristic.Unfold.double
        (printedCFTwoTaylorSignedCut31 A o P a b c d l m r u) (x.1,2*x.2) := by
    simpa only [Finsupp.smul_apply,smul_eq_mul] using
      congrArg (fun f : L P => f (x.1,2*x.2)) hCut
  rw [printedCFDoubleSameCoeff31] at hAt
  exact hAt.symm.trans hOdd

#print axioms printedCFTwoTaylorTrackedCutAtInt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
