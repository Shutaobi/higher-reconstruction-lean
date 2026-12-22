import HigherReconstruction.DiagonalSection31CFActualTwoTaylorHalfRead31
import HigherReconstruction.DiagonalSection31CFActualOddEvenGroundData31

/-! The actual odd two-aerial Taylor restricts to the SAME suspended
even CF Taylor on doubled ground inputs. This reads the entire output
vector, using the native double and Laurent shift, not only its class
or a selected scalar row. -/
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



theorem printedCFTwoTaylorHalfOnEven31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (i j : Key I) (w : List (E P)) :
    printedCFTwoTaylorHalf31 A o P i j (twiceInput w) =
      HigherReconstruction.Characteristic.Unfold.double (TaylorAt A o P [i,j] w) := by
  let v := twiceInput w
  let a : Fin v.length → P.S := fun p => (v.get p).1
  let e : Fin v.length → ℤ := fun p => (v.get p).2/2
  let F := printedCFTwoTaylorColumn31 A o P i j a
  have h := printedCFOddEvenGroundData31 (k:=k) w
  change List.ofFn (fun p => (a p,e p)) = w ∧
      charge true v = 2*(∑ p,e p) ∧
      (fun p : Fin v.length => ((v.get p).2:k)/2) = (fun p => (e p:k)) at h
  obtain ⟨hw,hcharge,hargs⟩ := h
  have he : TaylorAt A o P [i,j] w =
      shift (∑ p,e p) (printedCFFirstFiniteEval31 P (fun p => (e p:k)) F) := by
    rw [← hw]
    exact printedCFTwoTaylorColumn_even31 A o P i j a e
  have hsign : koszulSign k (cross true P.g v) = 1 := twice_sign P.g w
  change koszulSign k (cross true P.g (List.ofFn v.get)) •
      shift (charge true (List.ofFn v.get))
        (HigherReconstruction.Characteristic.Unfold.double
          (printedCFFirstFiniteEval31 P (fun p => ((v.get p).2:k)/2) F)) =
      HigherReconstruction.Characteristic.Unfold.double (TaylorAt A o P [i,j] w)
  rw [List.ofFn_get,hsign,one_smul,hcharge,hargs,he,double_shift]

#print axioms printedCFTwoTaylorHalfOnEven31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
