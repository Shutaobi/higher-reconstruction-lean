import HigherReconstruction.PaperJoins.Sec031TrueFilteredGenericFibrePackage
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



/-- The tail bound for the original physical first CF row, separately
from all claims concerning its primitive or its even partner. -/
theorem actual_first_singleton_mem_every_permitted_tail31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (j : Weight.Key I) (M s : ℤ) (hs : s≤ -M*intChange j+extChange j) :
    Unsuspend.move (wt true P.g) (physicalOddCF31 A o P [j])∈tail P .odd M s (Grid.index [j]) := by
  let p := Grid.index [j]
  let f := Unsuspend.move (wt true P.g) (physicalOddCF31 A o P [j])
  have keys : List.ofFn (fun _ : Fin 1=>j)=[j] := by simp [List.ofFn_succ]
  have good : Slice P true (p+1-intChange j) (intChange j) (extChange j) f := by
    simpa only [keys,Fin.sum_univ_one] using original_moved_all_physical_slices31 A o P
      (n:=1) (by decide) (fun _ : Fin 1=>j)
  have current : f∈oddC P p := (genuine_original_HKR_cycle_and_literal_restriction31 A o P j).1
  exact tail_mono P hs ((tail_iff P).mpr ⟨current,slice_threshold P good⟩)

/-- This abbreviation is deliberately a `def`. The seven statements
are defined and verified on variables, not whnf-repeated on the gigantic
CF graph, whose construction is untouched. -/
def literalClosedFilteredFibre31 (P : Palette k I) (p M s : ℤ) (f t : Arrays P) : Prop :=
  f∈tail P .odd M s p ∧ t∈tail P .even M s p ∧
  normalizedOddH31 P p f∈tail P .odd M s (p-1) ∧ δ (dg₁ P) p f=0 ∧
  restrict P f=t ∧ restrict P (normalizedOddH31 P p f)=0 ∧
  δ (dg₁ P) (p-1) (normalizedOddH31 P p f)=f-back P p t

theorem literalClosedFilteredFibre31.of_original_fibre (P : Palette k I)
    (p M s : ℤ) (f t : Arrays P) (ft : f∈tail P .odd M s p)
    (bundle : f∈oddC P p ∧ δ (dg₁ P) p f=0 ∧ restrict P f=t ∧
      restrict P (normalizedOddH31 P p f)=0 ∧
      δ (dg₁ P) (p-1) (normalizedOddH31 P p f)=f-back P p t) :
    literalClosedFilteredFibre31 P p M s f t :=
  any_true_normalized_fibre_in_its_tail31 P p M s f t ft bundle

#print axioms actual_first_singleton_mem_every_permitted_tail31
#print axioms literalClosedFilteredFibre31.of_original_fibre
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
