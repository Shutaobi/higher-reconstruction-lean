import HigherReconstruction.DiagonalSection31CFActualTaylorAtGroundOperator31
import HigherReconstruction.DiagonalSection31CFActualGroundTracks31
import HigherReconstruction.DiagonalSection31CFFirstLawFiniteColumn31

/-! For every original aerial list the actual suspended Taylor
determines one unique finite polynomial coefficient column at each
original exterior ground word. The ground positions are still separately
indexed and the overall Laurent period is factored exactly once. -/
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
variable {n : ℕ}

theorem printedCFActualTaylorFixedSymbol31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (a : Fin n → P.S) :
    ∃! F : PrintedCFFirstFiniteColumn31 P (Fin n), ∀ u : Fin n → ℤ,
      TaylorAt A o P js (List.ofFn (fun p => (a p,u p))) =
        shift (∑ p,u p) (printedCFFirstFiniteEval31 P (fun p => (u p:k)) F) := by
  let w := printedCFGroundTracks31 P a
  have h := printedCFActualTaylorAtGroundOperator31 (J:=Fin n) A o P js w
  change Wave P (0 + tally w) (fun u => TaylorAt A o P js (w.map (readG u))) at h
  rw [zero_add] at h
  obtain ⟨g,hg,hr⟩ := h
  obtain ⟨F,hF⟩ := printedCFFirstLawFiniteColumn31 P hg
  have hread (u : Fin n → ℤ) :
      TaylorAt A o P js (List.ofFn (fun p => (a p,u p))) =
        shift (∑ p,u p) (printedCFFirstFiniteEval31 P (fun p => (u p:k)) F) := by
    have hw : w.map (readG u) = List.ofFn (fun p => (a p,u p)) :=
      printedCFGroundTracks_read31 P a u
    have ht : MvPolynomial.eval u (tally w) = ∑ p,u p :=
      printedCFGroundTracks_period31 P a u
    rw [← hw,← ht,hF u]
    exact hr u
  refine ⟨F,hread,?_⟩
  intro G hG
  apply printedCFFirstFiniteColumn_unique31 P G F
  intro u
  have hh := congrArg (shift (-(∑ p,u p)) (k:=k) (B:=P.S)) ((hG u).symm.trans (hread u))
  simpa only [shift_join,add_neg_cancel,shift_zero] using hh

def printedCFActualTaylorColumn31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (a : Fin n → P.S) :
    PrintedCFFirstFiniteColumn31 P (Fin n) :=
  Classical.choose (printedCFActualTaylorFixedSymbol31 A o P js a).exists

theorem printedCFActualTaylorColumn_even31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (a : Fin n → P.S) (u : Fin n → ℤ) :
    TaylorAt A o P js (List.ofFn (fun p => (a p,u p))) =
      shift (∑ p,u p) (printedCFFirstFiniteEval31 P (fun p => (u p:k))
        (printedCFActualTaylorColumn31 A o P js a)) :=
  Classical.choose_spec (printedCFActualTaylorFixedSymbol31 A o P js a).exists u

#print axioms printedCFActualTaylorFixedSymbol31
#print axioms printedCFActualTaylorColumn_even31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
