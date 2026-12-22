import HigherReconstruction.DiagonalSection31CFActualTaylorHalfSupportLift31
import HigherReconstruction.DiagonalSection31CFActualTaylorColumnEvenWitness31
import HigherReconstruction.DiagonalSection31CFActualNativeSameSupportWeight31
import HigherReconstruction.DiagonalSection31CFActualTaylorPositiveEvenTail31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfAtGrade31

/-! Lift the original weight estimate from the genuine positive even
Taylor row to the actual odd half row. The witness even input can have
different Laurent periods, but never different exterior letters,
suspended degree, row, or relative output tag. -/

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

open HigherReconstruction.OddRoof.Taylor
  (Filtered weight printedCFNativeSameSupportWeight31)
open HigherReconstruction.OddRoof.Taylor.Prism (tail_iff)

theorem printedCFActualTaylorHalfArrayGrade31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) :
    HigherReconstruction.Characteristic.ArrayGraded
      (wt true P.g) (Grid.index js) (printedCFActualTaylorHalf31 A o P js) := by
  intro w z hz
  obtain ⟨y,hy,_⟩ := printedCFActualTaylorHalfSupportLift31 A o P js w z hz
  have h : printedCFActualTaylorHalf31 A o P js w (y.1,2*y.2+charge true w) ≠ 0 := by
    rw [hy]
    exact Finsupp.mem_support_iff.mp hz
  rw [← hy]
  exact printedCFActualTaylorHalfAtGrade31 A o P js w y h

theorem printedCFActualTaylorHalfPositiveFilter31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (W : ℕ) (js : List (Key I)) (hjs : js ≠ []) :
    Filtered P (W:ℤ) (Grid.depth W js) true (printedCFActualTaylorHalf31 A o P js) := by
  intro w z hz
  obtain ⟨y,hy,hpoly⟩ := printedCFActualTaylorHalfSupportLift31 A o P js w z hz
  obtain ⟨e,he⟩ := printedCFActualTaylorColumnEvenWitness31 A o P js (fun i => (w.get i).1) y hpoly
  let v : List (E P) := List.ofFn (fun p => ((w.get p).1,e p))
  let x : E P := (y.1,y.2+∑ p,e p)
  have hv : v.map Prod.fst = w.map Prod.fst := by
    simpa only [v,List.map_ofFn,Function.comp_def] using
      congrArg (List.map Prod.fst) (List.ofFn_get w)
  have hzy : y.1 = z.1 := congrArg (fun a : E P => a.1) hy
  have hzx : x.1 = z.1 := hzy
  have hs : x ∈ (TaylorAt A o P js v).support := Finsupp.mem_support_iff.mpr he
  have hge : wt false P.g x = degree (wt false P.g) v + Grid.index js :=
    taylor_typed A o P js v x hs
  have hgo : wt true P.g z = degree (wt true P.g) w + Grid.index js :=
    printedCFActualTaylorHalfArrayGrade31 A o P js w z hz
  rw [← printedCFNativeSameSupportWeight31 P (W:ℤ) hv hzx hge hgo]
  exact ((tail_iff P).mp (printedCFActualTaylorPositiveEvenTail31 A o P W js hjs)).2 v x hs

#print axioms printedCFActualTaylorHalfArrayGrade31
#print axioms printedCFActualTaylorHalfPositiveFilter31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
