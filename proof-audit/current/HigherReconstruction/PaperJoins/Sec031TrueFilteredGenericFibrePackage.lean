import HigherReconstruction.PaperJoins.Sec031OriginalMovedHKRReturnsFromAllSingletonPhysicalQTwo
import HigherReconstruction.PaperJoins.Sec031ActualAllPositiveThreeGradedSlicesAndNormalizedPrimitive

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
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow

universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]



/-- Preserve the same closed fibre package, at a generic cochain, in ALL
the named filtered spaces. No rewriting inside a physical graph term. -/
theorem any_true_normalized_fibre_in_its_tail31 (P : Palette k I)
    (p M s : ℤ) (f t : Arrays P) (ft : f∈tail P .odd M s p)
    (bundle : f∈oddC P p ∧ δ (dg₁ P) p f=0 ∧ restrict P f=t ∧
      restrict P (normalizedOddH31 P p f)=0 ∧
      δ (dg₁ P) (p-1) (normalizedOddH31 P p f)=f-back P p t) :
    f∈tail P .odd M s p ∧ t∈tail P .even M s p ∧
      normalizedOddH31 P p f ∈tail P .odd M s (p-1) ∧ δ (dg₁ P) p f=0 ∧
      restrict P f=t ∧ restrict P (normalizedOddH31 P p f)=0 ∧
      δ (dg₁ P) (p-1) (normalizedOddH31 P p f)=f-back P p t := by
  obtain ⟨_,hc,er,h0,bound⟩ := bundle
  subst t
  have et := (projection_every_tail P M s).preserves ft
  have ht : normalizedOddH31 P p f∈tail P .odd M s (p-1) := by
    have a := tail_totalH P ft
    have b := (projection_every_tail P M s).preserves a
    rw [normalizedOddH_eval31]
    exact (tail P .odd M s (p-1)).sub_mem a (tail_include P (tail_back P b))
  exact ⟨ft,et,ht,hc,rfl,h0,bound⟩

#print axioms any_true_normalized_fibre_in_its_tail31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
