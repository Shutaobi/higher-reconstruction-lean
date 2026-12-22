import HigherReconstruction.DiagonalSection31CFActualTaylorUnitAxisCoeff31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfAt31

/-! Normalization for the genuine positive odd half-column. Only
zeroing the actual unit's period is used; no odd Taylor identities
or restrictions on the other (possibly odd) ground letters. -/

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

theorem printedCFActualTaylorHalfPositiveNorm31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (hjs : js ≠ [])
    (w : List (E P)) (hw : (P.u,(0:ℤ)) ∈ w) :
    printedCFActualTaylorHalf31 A o P js w = 0 := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
  let a : Fin w.length → P.S := fun p => (w.get p).1
  let u : Fin w.length → k := fun p => ((w.get p).2:k)/2
  have ha : a i = P.u := congrArg Prod.fst hi
  have he : (w.get i).2 = 0 := congrArg Prod.snd hi
  have hu : u i = 0 := by simp only [u,he,Int.cast_zero,zero_div]
  let F := printedCFActualTaylorColumn31 A o P js a
  have hEval : printedCFFirstFiniteEval31 P u F = 0 := by
    apply Finsupp.ext
    intro y
    rw [printedCFFirstFiniteEval_at31,Finsupp.zero_apply]
    exact printedCFActualTaylorUnitAxisCoeff31 A o P js hjs a i ha y u hu
  change koszulSign k (cross true P.g (List.ofFn w.get)) •
    shift (charge true (List.ofFn w.get)) (HigherReconstruction.Characteristic.Unfold.double
      (printedCFFirstFiniteEval31 P u F)) = 0
  rw [hEval,map_zero,map_zero,smul_zero]

#print axioms printedCFActualTaylorHalfPositiveNorm31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
