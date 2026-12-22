import HigherReconstruction.HHAngularCFApplication

/-! The real two-aerial CF row of formula (9), on exactly its selected
chart. These are signed reads of the original output, not a new table. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem printedCFTwoRowComponent31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (i j : Key I) :
    component A o P [i,j] = Stokes.Configuration.Unsuspend.move (susp P) ((Cubic.selected A o P).map [i,j]) := by
  have h := congrFun (undo_taylor A o P) [i,j]
  change Stokes.Configuration.Unsuspend.move (susp P) (TaylorAt A o P [i,j]) = component A o P [i,j] at h
  rw [TaylorAt_positive A o P [i,j] (by simp)] at h
  exact h.symm

theorem printedCFGroundTwistStable31 (P : Palette k I) (w : List (Track J (E P))) :
    Stable (fun a => twist (susp P) (w.map (readG a))) := by
  induction w with
  | nil => exact Stable.fixed 0
  | cons x r ih =>
      simp only [List.map_cons,twist,List.length_map]
      exact ((Stable.letter x).mul (Stable.fixed (r.length:ℤ))).add ih

#print axioms printedCFTwoRowComponent31
#print axioms printedCFGroundTwistStable31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
