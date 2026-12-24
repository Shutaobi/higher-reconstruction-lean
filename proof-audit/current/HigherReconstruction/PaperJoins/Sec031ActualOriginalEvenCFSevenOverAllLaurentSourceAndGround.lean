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
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow




/-- Push the original, printed polynomial A.5 to the very same ordinary
augmented TaylorAt for arbitrary integral powers of all the aerial keys
AND all ground letters. The positive-source-arity requirement never
demands that any Fourier exponent, including a merged one, be nonnegative.
No assertion about odd mixed-parity words or unrestricted A5 is assumed. -/
theorem original_even_CF7_all_integral_aerial_and_ground31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (h : Unsuspend.PropositionA5 A o P) {n : ℕ} (hn : 0<n)
    (j : Fin n→Weight.Key I) :
    Unsuspend.post (Unsuspend.component A o P) j =
      Unsuspend.pre (Unsuspend.component A o P) (Grid.CFSource.B o k) j := by
  let C := Cubic.selected A o P
  have polynomial : C.PolynomialIdentity :=
    (Configuration.polynomial_iff A o P).mp ((Unsuspend.dictionary A o P).mp h)
  have augmented : TaylorAt A o P=Stokes.augment C.map := by
    funext L
    by_cases e : L=[]
    · subst L
      rw [TaylorAt_empty,Stokes.augment,if_pos rfl]
    · rw [Stokes.augment,if_neg e]
      exact TaylorAt_positive A o P L e
  have empty : C.map []=0 := (C.certified 0).nil
  have common :
      Stokes.outerQ (TaylorAt A o P) j=Stokes.innerQ (TaylorAt A o P) o j := by
    calc
      _ = Grid.LHS C.map j := by
        rw [augmented,Stokes.outer_pair _ j ⟨0,hn⟩,Stokes.absorb _ empty]
      _ = Motion.sourceBoundary C.map o j := C.all_laurent polynomial j
      _ = _ := by rw [augmented,Stokes.inner_pairs,Stokes.augment_source]
  have e := congrArg (fun f : Arrays P => Unsuspend.move (Unsuspend.susp P) f) common
  change Unsuspend.move (Unsuspend.susp P) (Stokes.outerQ (TaylorAt A o P) j) =
    Unsuspend.move (Unsuspend.susp P) (Stokes.innerQ (TaylorAt A o P) o j) at e
  rw [Unsuspend.move_post (Unsuspend.taylor_typed A o P),
    Unsuspend.move_pre (Unsuspend.bilateral (k:=k) o),Unsuspend.undo_taylor] at e
  exact neg_inj.mp e

#print axioms original_even_CF7_all_integral_aerial_and_ground31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
