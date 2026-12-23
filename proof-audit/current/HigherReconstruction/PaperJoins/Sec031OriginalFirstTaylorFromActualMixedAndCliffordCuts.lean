import HigherReconstruction.PaperJoins.Sec031OriginalAllMixedPBWComponentAndQ2Cut

/-! Restriction of the actual mixed first Taylor component on the original doubled
even word. The preceding public mixed result is imported, not copied. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation HigherReconstruction.HHBarMap
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open scoped Classical
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

private theorem actual_decode_double31 (P : Palette k I) (z : E P →₀ k) :
    P.odd.repr.symm ((Finsupp.lmapDomain k k (fun x : E P => (x.1,2*x.2))) z) =
      base (P.basic.repr.symm z) := by
  rw [← decode_base P z]
  apply congrArg P.odd.repr.symm
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single x c =>
    have hzero : HigherReconstruction.BarCoderivation.koszulSign k (0 : ℤ) = (1 : k) := by
      norm_num [HigherReconstruction.BarCoderivation.koszulSign]
    rw [push_single,zeroQ,hzero,mul_one]
    change Finsupp.mapDomain (fun v : E P => (v.1,2*v.2)) (Finsupp.single x c) =
      Finsupp.single (twice x) c
    simp only [Finsupp.mapDomain_single,twice]

/-- The manuscript's real restriction ρ∘U¹₁, not an abstract cohomology
isomorphism; equality holds on arbitrary input words of this fixed singleton
source and on the whole Finsupp of output labels, not just a normalized trace. -/
theorem original_restrict_mixed_first31 {K : Type u} [Field K] [LinearOrder K]
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (j : Weight.Key I) :
    restrict P (physicalOddCF31 A o P [j]) = Unsuspend.component A o P [j] := by
  funext w
  change P.basic.repr ((P.odd.repr.symm (physicalOddCF31 A o P [j] (w.map twice))).fst) = _
  have h := physicalOdd_evenInputs31 A o P [j] w
  change physicalOddCF31 A o P [j] (w.map twice) =
    (Finsupp.lmapDomain k k (fun x : E P => (x.1,2*x.2))) _ at h
  rw [h,actual_decode_double31]
  change P.basic.repr (P.basic.repr.symm _) = _
  exact P.basic.repr.apply_symm_apply _

#print axioms original_restrict_mixed_first31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
