import HigherReconstruction.PaperJoins.Sec031ActualOddPrimitiveOverTheSpecifiedEvenFibre
import HigherReconstruction.HHAngularCFDictionary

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


/-- Variable-level primitive calculation. Eliminating the named even
representative while f is a variable avoids any rewrite inside a CF row. -/
theorem actual_normalized_fibre_of_literal_cycle31
    (P : Palette k I) (p : ℤ) (f t : Arrays P)
    (cycle : f∈oddC P p ∧ δ (dg₁ P) p f=0 ∧ restrict P f=t) :
    f∈oddC P p ∧ δ (dg₁ P) p f=0 ∧ restrict P f=t ∧
      restrict P (normalizedOddH31 P p f)=0 ∧
      δ (dg₁ P) (p-1) (normalizedOddH31 P p f)=f-back P p t := by
  obtain ⟨mem,d,ht⟩ := cycle
  subst t
  exact ⟨mem,d,rfl,normalizedOddH_restrict31 P mem,normalizedOddH_boundary31 P mem d⟩

#print axioms actual_normalized_fibre_of_literal_cycle31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
