import HigherReconstruction.DiagonalSection31CFActualTaylorFixedSymbol31

/-! Read the original suspended even higher Taylor at exactly its native
output letter. The selected finite coefficient is the one already fixed
by all integral motions of the same ground word. -/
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

theorem printedCFActualTaylorColumnEvenAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (a : Fin n → P.S) (u : Fin n → ℤ) (y : E P) :
    TaylorAt A o P js (List.ofFn (fun p => (a p,u p))) (y.1,y.2+∑ p,u p) =
      MvPolynomial.eval (fun p => (u p:k)) (printedCFActualTaylorColumn31 A o P js a y) := by
  let r : ℤ := ∑ p,u p
  let F := printedCFActualTaylorColumn31 A o P js a
  let x := printedCFFirstFiniteEval31 P (fun p => (u p:k)) F
  have hi : Function.Injective (fun z : E P => (z.1,z.2+r)) := by
    intro z z' h
    change (z.1,z.2+r) = (z'.1,z'.2+r) at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (add_right_cancel h.2)
  have hy : shift r x (y.1,y.2+r) = x y := by
    simpa only [HigherReconstruction.Characteristic.Unfold.shift,Finsupp.lmapDomain_apply] using Finsupp.mapDomain_apply hi x y
  rw [printedCFActualTaylorColumn_even31 A o P js a u]
  change shift r x (y.1,y.2+r) = _
  exact hy.trans (printedCFFirstFiniteEval_at31 P (fun p => (u p:k)) F y)

#print axioms printedCFActualTaylorColumnEvenAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
