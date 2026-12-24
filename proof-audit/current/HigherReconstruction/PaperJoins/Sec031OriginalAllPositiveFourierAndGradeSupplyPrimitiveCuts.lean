import HigherReconstruction.PaperJoins.Sec031ActualOriginalOddFourierTagAllPositive
import HigherReconstruction.PaperJoins.Sec031ActualOrdinaryBraceNormalizedOnAllOriginalCuts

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

/-- Every original positive-arity odd graph component has the exact pair
of degrees required to make its full brace signs independent of the
integral period vector after normalization. No Stokes, closedness or
degree bound on its coefficients is assumed here. -/
theorem original_all_positive_odd_native_cut_rates31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) {n : ℕ} (hn : 0<n)
    (X : Fin n→Weight.Key I) :
    NativeCutRates31 P.g (Grid.index (List.ofFn X)) (∑ i,(X i).r)
      (physicalOddCF31 A o P (List.ofFn X)) := by
  intro w z hz
  have tag := original_odd_all_physical_exact_Fourier_tag31 A o P hn X w z hz
  have gr := original_physical_odd_all_graded31 A o P (List.ofFn X) w z hz
  rw [degree_wt] at gr
  simp only [wt,charge,step,one_mul] at gr
  have bare (t : List (E P)) : origin (fun s => P.g s+1) t = origin P.g t + (t.length:ℤ) := by
    induction t with
    | nil => simp [origin,degree]
    | cons a t ih =>
      simp only [origin,degree,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
      omega
  constructor
  · simpa [charge,step] using tag
  · rw [bare]
    omega

#print axioms original_all_positive_odd_native_cut_rates31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
