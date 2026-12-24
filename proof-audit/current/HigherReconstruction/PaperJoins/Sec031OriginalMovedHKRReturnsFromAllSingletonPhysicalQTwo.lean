import HigherReconstruction.PaperJoins.Sec031OriginalHKRPhysicalCycleAndLiteralRestriction
import HigherReconstruction.PaperJoins.Sec031TrueAnyNormalizedFibreOverSpecifiedLiteralCycle

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical BigOperators

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow

universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]


/-- The original moved CF first row, all j, lies in its specified even
HKR fibre, with the actual normalized primitive in precisely the zero
restriction fibre. This is a specialization of the abstract proof to
the separately kernel-checked genuine physical cycle. -/
theorem genuine_original_closed_HKR_and_specified_even_fibre31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (j : Weight.Key I) :
    let p := Grid.index [j]
    let f := Unsuspend.move (wt true P.g) (physicalOddCF31 A o P [j])
    let t := Cut.singleton P o j
    let h := normalizedOddH31 P p f
    f ∈ oddC P p ∧ δ (dg₁ P) p f=0 ∧ restrict P f=t ∧
      restrict P h=0 ∧ δ (dg₁ P) (p-1) h=f-back P p t :=
  actual_normalized_fibre_of_literal_cycle31 P (Grid.index [j])
    (Unsuspend.move (wt true P.g) (physicalOddCF31 A o P [j])) (Cut.singleton P o j)
    (genuine_original_HKR_cycle_and_literal_restriction31 A o P j)

#print axioms genuine_original_closed_HKR_and_specified_even_fibre31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
