import HigherReconstruction.HHAngularGraphOperator

/-! Give each ground position in the very same exterior word its own
formal exponent. Repeated exterior letters do not identify variables.
No independent Laurent exponents are assigned to the aerial keys. -/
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
variable {n : ℕ} (P : Palette k I)

def printedCFGroundTracks31 (a : Fin n → P.S) : List (Track (Fin n) (E P)) :=
  List.ofFn (fun i => ((a i,0),MvPolynomial.X i))

theorem printedCFGroundTracks_read31 (a : Fin n → P.S) (u : Fin n → ℤ) :
    (printedCFGroundTracks31 P a).map (readG u) = List.ofFn (fun i => (a i,u i)) := by
  simp only [printedCFGroundTracks31,List.map_ofFn,Function.comp_def,readG,axis,
    MvPolynomial.eval_X,zero_add]

theorem printedCFGroundTracks_period31 (a : Fin n → P.S) (u : Fin n → ℤ) :
    MvPolynomial.eval u (tally (printedCFGroundTracks31 P a)) = ∑ i,u i := by
  rw [printedCFGroundTracks31,tally_fn,map_sum]
  simp only [MvPolynomial.eval_X]

theorem printedCFGroundTracks_word31 (w : List (E P)) :
    (printedCFGroundTracks31 P (fun i : Fin w.length => (w.get i).1)).map
      (readG (fun i : Fin w.length => (w.get i).2)) = w := by
  rw [printedCFGroundTracks_read31]
  exact List.ofFn_get w

#print axioms printedCFGroundTracks_read31
#print axioms printedCFGroundTracks_period31
#print axioms printedCFGroundTracks_word31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
