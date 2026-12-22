import HigherReconstruction.DiagonalSection31CFActualTaylorTrackedSymbol31
import HigherReconstruction.DiagonalSection31CFActualTaylorEvenAt31
import HigherReconstruction.DiagonalSection31CFActualTaylorSameExterior31

/-! The polynomial obtained by affine substitution really computes the
same even Taylor on the actual shifted native ground word, at the
original output Laurent letter. Two equal exterior letters do not identify
their exponents; the native Fin-position is preserved. -/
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

theorem printedCFActualTaylorTrackedSymbolAtInt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (m : List (Track J (E P))) (y : E P) (u : Var J) :
    let w := m.map (readG u)
    MvPolynomial.eval (fun p => (u p:k)) (printedCFActualTaylorTrackedSymbol31 A o P js m y) =
      TaylorAt A o P js w (y.1,y.2+∑ i : Fin w.length,(w.get i).2) := by
  intro w
  let x : List (E P) := m.map Prod.fst
  have hxy : x.map Prod.fst = w.map Prod.fst := by
    simp only [x,w,List.map_map,Function.comp_def,readG,axis]
  have hn : x.length=w.length := by simp [x,w]
  have hArg (p : Fin x.length) :
      ((w.get (Fin.cast hn p)).2:k) =
        MvPolynomial.eval (fun q => (u q:k)) (printedCFTrackBaseArgs31 P m p) := by
    let j : Fin m.length := ⟨p.val,by simpa only [x,List.length_map] using p.isLt⟩
    have h : w.get (Fin.cast hn p) = readG u (m.get j) := by
      change (m.map (readG u)).get (Fin.cast hn p) = readG u (m.get j)
      simp only [List.get_eq_getElem,List.getElem_map]
      rfl
    rw [h]
    exact (printedCFTrackAxisPolynomialAtInt31 P (m.get j) u).symm
  rw [printedCFActualTaylorTrackedSymbolEval31]
  calc
    _ = MvPolynomial.eval (fun p : Fin w.length => ((w.get p).2:k))
        (printedCFActualTaylorColumn31 A o P js (fun p => (w.get p).1) y) :=
      printedCFActualTaylorEvalSameExterior31 A o P js x w y hxy _ _ hArg
    _ = _ := by
      have h := printedCFActualTaylorColumnEvenAt31 A o P js
        (fun p : Fin w.length => (w.get p).1) (fun p : Fin w.length => (w.get p).2) y
      change TaylorAt A o P js (List.ofFn w.get) (y.1,y.2+∑ i : Fin w.length,(w.get i).2) = _ at h
      rw [List.ofFn_get] at h
      exact h.symm

#print axioms printedCFActualTaylorTrackedSymbolAtInt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
