import HigherReconstruction.DiagonalSection31CFActualTaylorSameExterior31

/-! Canonical finite symbol SUPPORT, not just its value at one point,
is unchanged by changing the Laurent arguments on the same exterior
row. The shared original output y is tested on the whole integral grid
using the exact native Fin-position transport. -/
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





theorem printedCFActualTaylorColumnZeroOfSameExterior31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (x y : List (E P)) (z : E P)
    (h : x.map Prod.fst = y.map Prod.fst)
    (hz : printedCFActualTaylorColumn31 A o P js (fun p => (y.get p).1) z = 0) :
    printedCFActualTaylorColumn31 A o P js (fun p => (x.get p).1) z = 0 := by
  apply nat_grid
  intro q
  have hn : x.length=y.length := by simpa only [List.length_map] using congrArg List.length h
  let u : Fin x.length → k := fun j => ((q j:ℤ):k)
  let v : Fin y.length → k := fun j => u (Fin.cast hn.symm j)
  have hcast (j : Fin x.length) : Fin.cast hn.symm (Fin.cast hn j) = j := Fin.ext rfl
  have hv (j : Fin x.length) : v (Fin.cast hn j) = u j := by simp only [v,hcast]
  rw [atZ]
  change MvPolynomial.eval u (printedCFActualTaylorColumn31 A o P js (fun p => (x.get p).1) z) = 0
  rw [printedCFActualTaylorEvalSameExterior31 A o P js x y z h u v hv,hz,map_zero]

theorem printedCFActualTaylorColumnSupportSameExterior31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (x y : List (E P)) (h : x.map Prod.fst = y.map Prod.fst) :
    (printedCFActualTaylorColumn31 A o P js (fun p => (x.get p).1)).support =
      (printedCFActualTaylorColumn31 A o P js (fun p => (y.get p).1)).support := by
  ext z
  simp only [Finsupp.mem_support_iff]
  exact not_congr ⟨printedCFActualTaylorColumnZeroOfSameExterior31 A o P js y x z h.symm,
    printedCFActualTaylorColumnZeroOfSameExterior31 A o P js x y z h⟩

#print axioms printedCFActualTaylorColumnZeroOfSameExterior31
#print axioms printedCFActualTaylorColumnSupportSameExterior31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
