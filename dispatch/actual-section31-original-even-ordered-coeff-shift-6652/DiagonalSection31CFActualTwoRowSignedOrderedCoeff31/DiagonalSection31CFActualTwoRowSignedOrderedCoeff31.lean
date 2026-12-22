import HigherReconstruction.DiagonalSection31CFActualTwoRowSignedOrderedCut31
import HigherReconstruction.DiagonalSection31CFFirstLawFiniteColumn31

/-! The original signed ordered-cut coefficient, at the original output
letter after restoring the exact total ground Laurent shift. Its symbol
is finite and unique and keeps the same signed inner/outer evaluation. -/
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


theorem printedCFTwoTaylorSignedCutFiniteAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a b c d : Key I) (l m r : List (Track J (E P))) :
    let T := tally (l ++ (m ++ r))
    ∃! F : PrintedCFFirstFiniteColumn31 P J,
      (∀ u : Var J, printedCFTwoTaylorSignedCut31 A o P a b c d l m r u =
        shift (MvPolynomial.eval u T) (printedCFFirstFiniteEval31 P (fun i => (u i:k)) F)) ∧
      ∀ (u : Var J) (y : E P), printedCFTwoTaylorSignedCut31 A o P a b c d l m r u
        (y.1,y.2+MvPolynomial.eval u T) = MvPolynomial.eval (fun i => (u i:k)) (F y) := by
  intro T
  obtain ⟨x,hx,hr⟩ := printedCFTwoTaylorSignedCutWave31 A o P a b c d l m r
  obtain ⟨F,hF⟩ := printedCFFirstLawFiniteColumn31 P hx
  have hF' (u : Var J) : printedCFTwoTaylorSignedCut31 A o P a b c d l m r u =
      shift (MvPolynomial.eval u T) (printedCFFirstFiniteEval31 P (fun i => (u i:k)) F) := by
    rw [hF u]
    exact hr u
  refine ⟨F,⟨hF',?_⟩,?_⟩
  · intro u y
    let p := MvPolynomial.eval u T
    let x := printedCFFirstFiniteEval31 P (fun i => (u i:k)) F
    have hi : Function.Injective (fun z : E P => (z.1,z.2+p)) := by
      intro z z' h
      change (z.1,z.2+p) = (z'.1,z'.2+p) at h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (add_right_cancel h.2)
    rw [hF' u]
    change shift p x (y.1,y.2+p) = _
    have hy : shift p x (y.1,y.2+p) = x y := by
      simpa only [HigherReconstruction.Characteristic.Unfold.shift,Finsupp.lmapDomain_apply] using Finsupp.mapDomain_apply hi x y
    exact hy.trans (printedCFFirstFiniteEval_at31 P (fun i => (u i:k)) F y)
  · intro G hG
    apply printedCFFirstFiniteColumn_unique31 P G F
    intro u
    have h := congrArg (shift (-(MvPolynomial.eval u T)) (k:=k) (B:=P.S))
      ((hG.1 u).symm.trans (hF' u))
    simpa only [shift_join,add_neg_cancel,shift_zero] using h

#print axioms printedCFTwoTaylorSignedCutFiniteAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
