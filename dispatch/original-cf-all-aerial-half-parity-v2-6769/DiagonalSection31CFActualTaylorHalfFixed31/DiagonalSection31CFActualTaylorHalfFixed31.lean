import HigherReconstruction.DiagonalSection31CFActualTaylorHalfAt31
import HigherReconstruction.OddRoofWeight

/-! The actual assembled half Taylor, for every aerial list, has its
native parity in all output positions. Wrong Laurent parity is excluded
by shift/double of the actual finite polynomial column, not by an axiom. -/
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

theorem printedCFActualTaylorHalfFixed31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) : Fixed (printedCFActualTaylorHalf31 A o P js) := by
  classical
  apply fixed_of_parity
  intro w z hz
  let x := printedCFFirstFiniteEval31 P (fun i : Fin w.length => ((w.get i).2:k)/2)
    (printedCFActualTaylorColumn31 A o P js (fun i => (w.get i).1))
  change z ∈ (koszulSign k (cross true P.g (List.ofFn w.get)) •
    shift (charge true (List.ofFn w.get)) (HigherReconstruction.Characteristic.Unfold.double x)).support at hz
  rw [List.ofFn_get] at hz
  have hz' := Finsupp.support_smul hz
  rw [HigherReconstruction.Characteristic.Unfold.shift,Finsupp.lmapDomain_apply] at hz'
  obtain ⟨y,hy,hyz⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz')
  rw [HigherReconstruction.Characteristic.Unfold.double,Finsupp.lmapDomain_apply] at hy
  obtain ⟨b,_,hby⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
  have ht : z.2 = 2*b.2 + charge true w := by
    rw [← hyz,← hby]
  have hw : charge true w = degree chargeQ w := by
    simp only [charge,step,one_mul,degree,chargeQ]
  rw [ht,← hw]
  change (2*b.2+charge true w)%2 = charge true w%2
  omega

#print axioms printedCFActualTaylorHalfFixed31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
