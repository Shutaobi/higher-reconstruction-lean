import HigherReconstruction.PaperJoins.Sec031OriginalFirstTaylorFromActualMixedAndCliffordCuts
import HigherReconstruction.HHAngularCFGersten
import HigherReconstruction.DiagonalAngularCFOrderedBasis
import HigherReconstruction.HHAngularCFReference

/-! Private candidate, not compiled.  No input assuming a sign commutes, a
cochain is closed, or a Taylor comparison holds.  Both native named moves and the signs in raw9 are used explicitly.
Source declarations checked in the publicly frozen migration snapshot. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap
open PolyComparison PolyComparison.Flow Unsuspend
open scoped Classical
universe v
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

/-- The scalar can be an *arbitrary* function of the whole input word, not a
constant. This follows from locality of the original decoder: evaluating
the left side at w reads only f (w.map twice), and that decoder is linear. -/
theorem actual_restrict_word_scalar31 (P : Palette k I)
    (s : List (E P) → k) (f : Arrays P) (w : List (E P)) :
    restrict P (fun a => s a • f a) w = s (w.map twice) • restrict P f w := by
  exact congrFun (map_smul (restrict P) (s (w.map twice)) f) w

/-- All source-list lengths, all ground words, all output coefficients. -/
private theorem actual_decode_even_image_all31 (P : Palette k I) (z : E P →₀ k) :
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

variable {K : Type v} [Field K] [LinearOrder K]
variable (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)

theorem original_restrict_mixed_all_sources31 (X : List (Weight.Key I)) :
    restrict P (physicalOddCF31 A o P X) = Unsuspend.component A o P X := by
  funext w
  change P.basic.repr ((P.odd.repr.symm (physicalOddCF31 A o P X (w.map twice))).fst) = _
  have h := physicalOdd_evenInputs31 A o P X w
  change physicalOddCF31 A o P X (w.map twice) =
    (Finsupp.lmapDomain k k (fun x : E P => (x.1,2*x.2))) _ at h
  rw [h,actual_decode_even_image_all31]
  change P.basic.repr (P.basic.repr.symm _) = _
  exact P.basic.repr.apply_symm_apply _

omit [CharZero k] in
theorem actual_twice_susp31 (x : E P) :
    wt true P.g (twice x) = Unsuspend.susp P x := by
  exact HigherReconstruction.OddRoof.Taylor.doubled_degree P.g x

omit [CharZero k] in
theorem actual_twice_twist31 (w : List (E P)) :
    Unsuspend.twist (wt true P.g) (w.map twice) = Unsuspend.twist (Unsuspend.susp P) w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.map_cons, Unsuspend.twist, List.length_map, actual_twice_susp31 P, ih]

/-- This is the named existing HHAngularCFGersten.move, on arbitrary actual
cochains, not a replacement linear map. It uses Taylor.doubled_degree and
HHAngularCFPassage.twist with its original right-tail length. -/
theorem original_restrict_commutes_with_move31 (f : Arrays P) :
    HigherReconstruction.OddRoof.Taylor.restrict P
      (Unsuspend.move (wt true P.g) f) =
        Unsuspend.move (Unsuspend.susp P) (HigherReconstruction.OddRoof.Taylor.restrict P f) := by
  funext w
  change (restrict P (fun a => koszulSign k (Unsuspend.twist (wt true P.g) a) • f a)) w =
    koszulSign k (Unsuspend.twist (Unsuspend.susp P) w) • restrict P f w
  rw [actual_restrict_word_scalar31,actual_twice_twist31]

theorem original_named_move_all_physical_rows31 (X : List (Weight.Key I)) :
    restrict P (Unsuspend.move (wt true P.g) (physicalOddCF31 A o P X)) =
      Unsuspend.move (Unsuspend.susp P) (Unsuspend.component A o P X) := by
  rw [original_restrict_commutes_with_move31, original_restrict_mixed_all_sources31]

/-- Expanded suspension move, all sources and ground words, with the native
odd/even twists on the two sides and *the same* original component. -/
theorem original_restrict_suspended_mixed_all_sources31 (X : List (Weight.Key I)) :
    restrict P (fun w => koszulSign k (Unsuspend.twist (wt true P.g) w) • physicalOddCF31 A o P X w) =
      fun w => koszulSign k (Unsuspend.twist (Unsuspend.susp P) w) • Unsuspend.component A o P X w := by
  funext w
  rw [actual_restrict_word_scalar31,actual_twice_twist31,original_restrict_mixed_all_sources31]

/-- The sign of raw9 need never be cancelled by restricting to test words
having zero twist. This is the actual suspended first component as a complete
array, including arbitrary negative Fourier degrees and arbitrary arity. -/
theorem original_signed_singleton_is_cut31 (j : Weight.Key I) :
    (fun w => koszulSign k (Unsuspend.twist (Unsuspend.susp P) w) • Unsuspend.component A o P [j] w) =
      HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut.singleton P o j := by
  classical
  let C := Cubic.selected A o P
  have tab : C.program.table o [j] = HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut.singleton P o j := by
    change (A.program o C.ground C.rows).table o [j] = _
    exact (A.table_mixed o C.ground C.rows [j] (by simp)).trans (A.first_all o C.ground C.rows j)
  funext w
  have r := congrFun (congrFun (Unsuspend.raw9 o P A.volumes) [j]) w
  change top o P A.volumes [j] w =
    koszulSign k (Unsuspend.twist (Unsuspend.susp P) w) • Unsuspend.row9 o P A.volumes [j] w at r
  calc
    _ = koszulSign k (Unsuspend.twist (Unsuspend.susp P) w) • Unsuspend.row9 o P A.volumes [j] w := by
      rw [Unsuspend.component,if_neg (by simp),Grid.Sym.single]
    _ = top o P A.volumes [j] w := r.symm
    _ = first o P j w := congrFun (congrFun (all_slots A o P).symm [j]) w
    _ = HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut.singleton P o j w := (first_selected A o P j w).symm.trans (congrFun tab w)

theorem original_suspended_mixed_singleton_restricts_to_cut31 (j : Weight.Key I) :
    restrict P (fun w => koszulSign k (Unsuspend.twist (wt true P.g) w) • physicalOddCF31 A o P [j] w) =
      HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut.singleton P o j :=
  (original_restrict_suspended_mixed_all_sources31 A o P [j]).trans
    (original_signed_singleton_is_cut31 A o P j)

/-- The singleton endpoint in exactly the two named pre-existing conventions. -/
theorem original_named_move_restricts_to_singleton31 (j : Weight.Key I) :
    restrict P (Unsuspend.move (wt true P.g) (physicalOddCF31 A o P [j])) =
      HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut.singleton P o j := by
  rw [original_named_move_all_physical_rows31]
  exact original_signed_singleton_is_cut31 A o P j

#print axioms original_restrict_commutes_with_move31
#print axioms original_named_move_all_physical_rows31
#print axioms original_named_move_restricts_to_singleton31
#print axioms actual_restrict_word_scalar31
#print axioms original_restrict_mixed_all_sources31
#print axioms actual_twice_twist31
#print axioms original_restrict_suspended_mixed_all_sources31
#print axioms original_signed_singleton_is_cut31
#print axioms original_suspended_mixed_singleton_restricts_to_cut31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
