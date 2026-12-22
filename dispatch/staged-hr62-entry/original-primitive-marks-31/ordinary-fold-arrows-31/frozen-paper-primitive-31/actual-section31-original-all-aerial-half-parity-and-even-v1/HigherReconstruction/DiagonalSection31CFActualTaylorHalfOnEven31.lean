import HigherReconstruction.DiagonalSection31CFActualTaylorHalfAt31
import HigherReconstruction.DiagonalSection31CFActualOddEvenGroundData31

/-! For every original aerial list the actual half Taylor agrees with
its own even Taylor on the exact doubled ground word. -/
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



theorem printedCFActualTaylorHalfOnEven31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (w : List (E P)) :
    printedCFActualTaylorHalf31 A o P js (twiceInput w) =
      HigherReconstruction.Characteristic.Unfold.double (TaylorAt A o P js w) := by
  let v := twiceInput w
  let a : Fin v.length → P.S := fun p => (v.get p).1
  let e : Fin v.length → ℤ := fun p => (v.get p).2/2
  let F := printedCFActualTaylorColumn31 A o P js a
  have h := printedCFOddEvenGroundData31 (k:=k) w
  change List.ofFn (fun p => (a p,e p)) = w ∧
      charge true v = 2*(∑ p,e p) ∧
      (fun p : Fin v.length => ((v.get p).2:k)/2) = (fun p => (e p:k)) at h
  obtain ⟨hw,hcharge,hargs⟩ := h
  have he : TaylorAt A o P js w =
      shift (∑ p,e p) (printedCFFirstFiniteEval31 P (fun p => (e p:k)) F) := by
    rw [← hw]
    exact printedCFActualTaylorColumn_even31 A o P js a e
  have hsign : koszulSign k (cross true P.g v) = 1 := twice_sign P.g w
  change koszulSign k (cross true P.g (List.ofFn v.get)) •
      shift (charge true (List.ofFn v.get))
        (HigherReconstruction.Characteristic.Unfold.double
          (printedCFFirstFiniteEval31 P (fun p => ((v.get p).2:k)/2) F)) =
      HigherReconstruction.Characteristic.Unfold.double (TaylorAt A o P js w)
  rw [List.ofFn_get,hsign,one_smul,hcharge,hargs,he,double_shift]

#print axioms printedCFActualTaylorHalfOnEven31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
