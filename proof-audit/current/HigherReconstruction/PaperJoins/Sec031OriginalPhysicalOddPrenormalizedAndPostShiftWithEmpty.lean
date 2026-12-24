import HigherReconstruction.PaperJoins.Sec031OriginalAllArityBothCF7SidesOnDoubledEvenGround
import HigherReconstruction.PaperJoins.Sec031OriginalPhysicalCliffordProductAndMovedDifferential
import HigherReconstruction.PaperJoins.Sec031OriginalOddEmptySourceIsFullCliffordProduct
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
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow






/-- The actual full suspended Clifford table, not the even selected table
and not the normalized alternating interpolation (whose values are exterior). -/
def genuineOriginalSuspendedOddRow31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (X : List (Weight.Key I)) : Arrays P :=
  Unsuspend.move (wt true P.g) (physicalOddCF31 A o P X)

theorem genuine_actual_zeroth_shifted_odd_row_is_its_DG_multiplication31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) :
    genuineOriginalSuspendedOddRow31 A o P [] = mu₁ P := by
  have h : physicalOddCF31 A o P []=actualOrdinaryOddProduct31 P := actual_empty_clifford_whole31 A o P
  unfold genuineOriginalSuspendedOddRow31
  rw [h,← original_move_actual_odd_product31]
  exact Unsuspend.shunt_twice _ _

/-- Formula (7) after shifting the original target by one.
The actual χ(index(a)-1) belongs to the first source block; this is
not the plain target bracket. The factor 1/2 remains outside all shuffles. -/
def originalShiftedOddOuter31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {n : ℕ} (X : Fin n→Weight.Key I) : Arrays P :=
  (2:k)⁻¹ • Grid.Sym.orderedFaces (P:=P) X (fun a b=>
    Weight.χ k (Grid.index a-1) • Taylor.bracket (wt true P.g) (Grid.index a) (Grid.index b)
       (genuineOriginalSuspendedOddRow31 A o P a) (genuineOriginalSuspendedOddRow31 A o P b))

/-- No Eq. (7) assumption: the *same* minus sign is exhibited separately
on the shifted TARGET and the shifted SOURCE using genuine graded rows and
the source bilateral Cattaneo–Felder coefficients, respectively. -/
theorem actual_both_converted_CF7_sides_have_the_same_negative_sign31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {n : ℕ} (X:Fin n→Weight.Key I) :
    Unsuspend.move (wt true P.g) (actual_odd_post_seven31 A o P X) = -originalShiftedOddOuter31 A o P X ∧
    Unsuspend.move (wt true P.g) (Unsuspend.pre (physicalOddCF31 A o P) (Grid.CFSource.B o k) X) =
       -Stokes.source (genuineOriginalSuspendedOddRow31 A o P) o X := by
  classical
  have one (a b:List (Weight.Key I)) :=
    Unsuspend.move_Q₂ (original_physical_odd_all_graded31 A o P a)
      (original_physical_odd_all_graded31 A o P b)
  have coeff : ∀i j t,Grid.CFSource.B o k i j t= -Weight.entry t (Grid.pair o k i j) :=
    Unsuspend.bilateral o
  constructor
  · simp only [actual_odd_post_seven31,originalShiftedOddOuter31,Grid.Sym.orderedFaces,map_smul,map_sum,
      one,smul_neg,Finset.sum_neg_distrib,genuineOriginalSuspendedOddRow31]
  · simp only [Unsuspend.pre,Stokes.source,map_neg,map_smul,map_sum,Unsuspend.support_eq (Unsuspend.bilateral (k:=k) o),
      coeff,neg_smul,smul_neg,Finset.sum_neg_distrib,genuineOriginalSuspendedOddRow31]

#print axioms genuine_actual_zeroth_shifted_odd_row_is_its_DG_multiplication31
#print axioms actual_both_converted_CF7_sides_have_the_same_negative_sign31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
