import HigherReconstruction.PaperJoins.Sec031ActualAllPositiveThreeGradedSlicesAndNormalizedPrimitive
import HigherReconstruction.PaperJoins.Sec031OriginalPositiveOddRowsPreserveStrictUnit

set_option maxRecDepth 6000
set_option maxHeartbeats 1300000
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open PolyComparison PolyComparison.Flow
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {K : Type u} [Field K] [LinearOrder K]

/-- The actual original moved CF row, before any averaging, and the
specified normalized comparison homotopy both lie on the *fixed* side
of every source-filtered tail. This does not assume the higher Stokes
identity, and being fixed is not the same as being detected injectively
by the even restriction on arbitrary cochains. -/
theorem original_all_positive_CF_and_named_H_are_in_every_fixed_tail31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) {n : ℕ} (hn : 0<n)
    (X : Fin n→Weight.Key I) (M s : ℤ)
    (hs : s≤ -M*(∑ i,intChange (X i))+(∑ i,extChange (X i))) :
    let js := List.ofFn X
    let p := Grid.index js
    let f := Unsuspend.move (wt true P.g) (physicalOddCF31 A o P js)
    let h := normalizedOddH31 P p f
    f∈tail P .fixed M s p ∧ h∈tail P .fixed M s (p-1) := by
  let js := List.ofFn X
  let p := Grid.index js
  let U := physicalOddCF31 A o P js
  let f := Unsuspend.move (wt true P.g) U
  let h := normalizedOddH31 P p f
  have tri := original_moved_all_physical_slices31 A o P hn X
  have htri := actual_normalized_odd_primitive_same_slice31 P (p:=p) tri
  have gap : (∑ i,intChange (X i))-(∑ i,extChange (X i))=2*(∑ i,(X i).r) := by
    simpa only [Ordinary.label,List.map_ofFn,Function.comp_def,List.sum_ofFn] using
      Ordinary.key_gap (List.ofFn X)
  have par : Even ((∑ i,intChange (X i))-(∑ i,extChange (X i))) := by
    refine ⟨∑ i,(X i).r,?_⟩
    omega
  have graded := original_physical_odd_all_graded31 A o P js
  have strict := original_physical_odd_positive_normal31 A o P js
    (by simp [js,Nat.ne_of_gt hn])
  have mem : f∈oddC P p := by
    refine ⟨?_,Unsuspend.shunt_graded (wt true P.g) p U graded⟩
    intro w hw
    change koszulSign k (Unsuspend.twist (wt true P.g) w) • physicalOddCF31 A o P js w=0
    rw [strict w hw,smul_zero]
  have fix : f∈tail P .fixed M s p :=
    tail_mono P hs ((tail_iff P).mpr
      ⟨⟨mem,mem_fixed.mpr (slice_fixed P tri par)⟩,slice_threshold P tri⟩)
  have ft := tail_include P fix
  have ht : h∈tail P .odd M s (p-1) := by
    have a := tail_totalH P ft
    have b := (projection_every_tail P M s).preserves a
    change normalizedOddH31 P p f∈_
    rw [normalizedOddH_eval31]
    exact (tail P .odd M s (p-1)).sub_mem a (tail_include P (tail_back P b))
  exact ⟨fix,⟨⟨ht.1,mem_fixed.mpr (slice_fixed P htri par)⟩,ht.2⟩⟩

#print axioms original_all_positive_CF_and_named_H_are_in_every_fixed_tail31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
