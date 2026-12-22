import HigherReconstruction.DiagonalSection31CFActualTwoRowWave31
import HigherReconstruction.DiagonalSection31CFFirstLawFiniteColumn31

/-! One unique finite native coefficient symbol for the actual two-aerial
CF Taylor map on each fixed tracked ground word. The operation itself,
its labels, and its analytic input are the same ones as formula (9).
Only the common ground Laurent shift is factored out. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem printedCFTwoRowFiniteColumn31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (i j : Key I) (w : List (Track J (E P))) :
    ∃! F : PrintedCFFirstFiniteColumn31 P J, ∀ u : Var J,
      component A o P [i,j] (w.map (readG u)) =
        shift (MvPolynomial.eval u (tally w))
          (printedCFFirstFiniteEval31 P (fun a => (u a:k)) F) := by
  have hh := printedCFTwoRowOperator31 (J:=J) A o P i j w
  change Wave P (0 + tally w) (fun u => component A o P [i,j] (w.map (readG u))) at hh
  rw [zero_add] at hh
  obtain ⟨x,hx,hr⟩ := hh
  obtain ⟨F,hF⟩ := printedCFFirstLawFiniteColumn31 P hx
  have hF' (u : Var J) : component A o P [i,j] (w.map (readG u)) =
      shift (MvPolynomial.eval u (tally w))
        (printedCFFirstFiniteEval31 P (fun a => (u a:k)) F) := by
    rw [hF u]
    exact hr u
  refine ⟨F,hF',?_⟩
  intro G hG
  apply printedCFFirstFiniteColumn_unique31 P G F
  intro u
  have h := congrArg (shift (-(MvPolynomial.eval u (tally w))) (k:=k) (B:=P.S))
    ((hG u).symm.trans (hF' u))
  simpa only [shift_join,add_neg_cancel,shift_zero] using h

#print axioms printedCFTwoRowFiniteColumn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
