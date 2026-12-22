import HigherReconstruction.DiagonalSection31CFActualTaylorFixedSymbol31
import HigherReconstruction.DiagonalSection31CFActualGroundExteriorGet31

/-! Transfer one actual chosen finite CF symbol at a fixed exterior
word when its Laurent labels change. The scalar arguments are matched
position by position in the same word, and the original output sector
is kept. This is a genuine dependent reindex, not a new polynomial. -/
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




theorem printedCFActualTaylorEvalSameExterior31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (x y : List (E P)) (z : E P)
    (h : x.map Prod.fst = y.map Prod.fst)
    (u : Fin x.length → k) (v : Fin y.length → k)
    (hv : ∀ q, v (Fin.cast (show x.length = y.length from
      by simpa only [List.length_map] using congrArg List.length h) q) = u q) :
    MvPolynomial.eval u (printedCFActualTaylorColumn31 A o P js (fun q => (x.get q).1) z) =
      MvPolynomial.eval v (printedCFActualTaylorColumn31 A o P js (fun q => (y.get q).1) z) := by
  have castEval {n m : ℕ} (hn : n=m) (U : Fin n → P.S) (V : Fin m → P.S)
      (e : Fin n → k) (f : Fin m → k)
      (he : ∀ q, f (Fin.cast hn q) = e q) (hU : ∀ q, V (Fin.cast hn q) = U q) :
      MvPolynomial.eval e (printedCFActualTaylorColumn31 A o P js U z) =
        MvPolynomial.eval f (printedCFActualTaylorColumn31 A o P js V z) := by
    cases hn
    have hn₁ : V = U := funext hU
    have hn₂ : f = e := funext he
    rw [hn₁,hn₂]
  have hn : x.length = y.length := by
    simpa only [List.length_map] using congrArg List.length h
  exact castEval hn (fun q => (x.get q).1) (fun q => (y.get q).1) u v hv
    (fun q => (printedCFGroundExteriorGet31 x y h hn q).symm)

#print axioms printedCFActualTaylorEvalSameExterior31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
