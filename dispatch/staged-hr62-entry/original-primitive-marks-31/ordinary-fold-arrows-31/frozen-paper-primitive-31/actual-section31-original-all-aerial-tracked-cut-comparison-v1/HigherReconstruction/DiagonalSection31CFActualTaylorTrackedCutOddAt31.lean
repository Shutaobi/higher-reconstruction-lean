import HigherReconstruction.DiagonalSection31CFActualTaylorTrackedCutPolynomial31
import HigherReconstruction.DiagonalSection31CFActualTaylorTrackedSymbolMatchedEval31
import HigherReconstruction.DiagonalSection31CFActualTrackHalfMatchInsert31
import HigherReconstruction.DiagonalSection31CFActualTaylorSupportExterior31
import HigherReconstruction.DiagonalSection31CFActualTaylorOddCutSum31

/-! The original local odd CF cut on genuinely matched native ground
letters is its signed common affine polynomial evaluated at the actual
half exponents, times the ONE common original native crossing. The
finite support on both sides is the same canonical inner support. -/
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

theorem printedCFActualTaylorTrackedCutOddAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js ks : List (Key I))
    (l m r : List (Track J (E P))) (lo mo ro : List (E P)) (u : J → k)
    (hl : printedCFTrackHalfMatch31 P u l lo) (hm : printedCFTrackHalfMatch31 P u m mo)
    (hr : printedCFTrackHalfMatch31 P u r ro) (v : P.S) (t : ℤ) :
    let w := lo ++ (mo ++ ro)
    koszulSign k (Grid.index ks * degree (wt true P.g) lo) *
      (Finsupp.linearCombination k (fun z => printedCFActualTaylorHalf31 A o P js (lo ++ z::ro))
        (printedCFActualTaylorHalf31 A o P ks mo)) (v,2*t+charge true w) =
      koszulSign k (cross true P.g w) *
        MvPolynomial.eval u (printedCFActualTaylorTrackedCutPolynomial31 A o P js ks l m r v t) := by
  intro w
  have hOrigin : origin P.g (l.map Prod.fst) = origin P.g lo :=
    congrArg (degree P.g) (printedCFTrackHalfMatch_ext31 P u hl)
  have hSupport := printedCFActualTaylorColumnSupportSameExterior31 A o P ks
    (m.map Prod.fst) mo (printedCFTrackHalfMatch_ext31 P u hm)
  have hSum :
      (∑ y ∈ (printedCFActualTaylorColumn31 A o P ks (fun i => ((m.map Prod.fst).get i).1)).support,
        MvPolynomial.eval u (printedCFActualTaylorTrackedSymbol31 A o P ks m y) *
          MvPolynomial.eval u (printedCFActualTaylorTrackedSymbol31 A o P js
            (l ++ printedCFRelativeOutputTrack31 P m y::r) (v,t-y.2))) =
      ∑ y ∈ (printedCFActualTaylorColumn31 A o P ks (fun i => (mo.get i).1)).support,
        printedCFActualTaylorOddCutUnsigned31 A o P js ks lo mo ro y v t := by
    rw [hSupport]
    apply Finset.sum_congr rfl
    intro y _
    have h₁ := printedCFActualTaylorTrackedSymbolMatchedEval31 A o P ks m mo u y hm
    have hh := printedCFTrackHalfMatch_insert31 P u hl hm hr y
    have h₂ := printedCFActualTaylorTrackedSymbolMatchedEval31 A o P js _ _ u (v,t-y.2) hh
    have hmul {x x' y y' : k} (hx : x=x') (hy : y=y') : x*y=x'*y' := by rw [hx,hy]
    exact hmul h₁ h₂
  rw [printedCFActualTaylorOddCutSumAt31]
  simp only [printedCFActualTaylorTrackedCutPolynomial31,map_mul,MvPolynomial.eval_C,map_sum,
    hOrigin,hSum,HigherReconstruction.BarMarked.koszulSign_add,mul_assoc,w]

#print axioms printedCFActualTaylorTrackedCutOddAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
