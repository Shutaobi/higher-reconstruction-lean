import HigherReconstruction.HHBarCharAxisTest
import HigherReconstruction.DiagonalRegularCoefficients

/-! Coordinate lines through the closed diagonal point in the completed ring.
The ratio line keeps both periods; an omitted z-line identifies periods
and keeps only one variable. Cancellation on these lines avoids differentiating
an unknown choice of closed lift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution FormalDiagonalCoordinates
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalRegularCoefficients LaurentEvaluateOne

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

def cutLine (k : Type*) [Field k] : Option I → Coeff k I →+* Coeff k I
  | none => FormalCoordinateErasure.erase Finset.univ
  | some i => (MvPowerSeries.map
     ((algebraMap k (Periodic k)).comp (evalOne k).toRingHom)).comp
       (FormalCoordinateErasure.erase (Finset.univ.erase (Sum.inl i)))

def line (k : Type*) [Field k] (i : Option I) :
    S k I →+* S k I :=
  AddMonoidAlgebra.mapRangeRingHom ℤ (cutLine k i)

theorem cut_y (i : Option I) (j : I) : cutLine k i (y j) = 0 := by
  cases i with
  | none => rw [cutLine,y,FormalCoordinateErasure.erase_X,if_pos (Finset.mem_univ _)]
  | some i =>
    rw [cutLine,RingHom.comp_apply,y,FormalCoordinateErasure.erase_X,if_pos (by simp),map_zero]

theorem cut_z (i : Option I) (j : I) :
    cutLine k i (z j) = if i = some j then z j else 0 := by
  cases i with
  | none =>
    rw [cutLine,z,FormalCoordinateErasure.erase_X,if_pos (Finset.mem_univ _)]
    simp
  | some i =>
    by_cases h : i = j
    · subst j
      rw [cutLine,RingHom.comp_apply,z,FormalCoordinateErasure.erase_X,if_neg (by simp),
        MvPowerSeries.map_X,if_pos rfl]
    · rw [cutLine,RingHom.comp_apply,z,FormalCoordinateErasure.erase_X,if_pos (by simp [Ne.symm h]),
        map_zero,if_neg (by simp [h])]

theorem cut_ratio (i : Option I) :
    cutLine k i ratio = if i = none then ratio else 1 := by
  cases i with
  | none => rw [cutLine,ratio,FormalCoordinateErasure.erase_C,if_pos rfl]
  | some i =>
    rw [cutLine,RingHom.comp_apply,ratio,FormalCoordinateErasure.erase_C,MvPowerSeries.map_C,
      RingHom.comp_apply]
    change MvPowerSeries.C (algebraMap k (Periodic k) (evalOne k (AddMonoidAlgebra.single 1 1))) = _
    simp
    exact map_one (MvPowerSeries.C : Periodic k →+* Coeff k I)

theorem line_put (i : Option I) (x : Coeff k I) : line k i (put x) = put (cutLine k i x) :=
  AddMonoidAlgebra.mapRangeRingHom_single _ _ _

theorem line_a (i j : Option I) :
    line k i (aTuple j) =
      if i = j then line k i (aTuple i) else 0 := by
  by_cases h : i = j
  · subst j; rw [if_pos rfl]
  rw [if_neg h]
  cases j with
  | none => rw [aTuple,line_put,map_sub,map_one,cut_ratio,if_neg h,sub_self,map_zero]
  | some j => rw [aTuple,line_put,map_sub,cut_z,if_neg h,cut_y,sub_zero,map_zero]

theorem line_regular (i : Option I) (x : S k I) (h : line k i (aTuple i) * x = 0) :
    x = 0 := by
  cases i with
  | none =>
    rw [aTuple,line_put,map_sub,map_one,cut_ratio,if_pos rfl] at h
    exact first_axis_regular _ h
  | some i =>
    rw [aTuple,line_put,map_sub,cut_z,if_pos rfl,cut_y,sub_zero] at h
    exact laurent_const_regular (z i) (FormalCoordinateErasure.coordinate_regular _) _ h

def baseResidue (k I : Type*) [Field k] [Fintype I] [DecidableEq I] : Coeff k I →+* k :=
  MvPowerSeries.constantCoeff.comp baseSpec

theorem baseResidue_X (j : I ⊕ I) : baseResidue k I (X j) = 0 := by
  change constantCoeff (evalSeries k (closeHom (X j))) = 0
  cases j with
  | inl i =>
    change constantCoeff (evalSeries k (closeHom (z i))) = 0
    rw [close_z,evalSeries,MvPowerSeries.map_X,constantCoeff_X]
  | inr i =>
    change constantCoeff (evalSeries k (closeHom (y i))) = 0
    rw [close_y,evalSeries,MvPowerSeries.map_X,constantCoeff_X]

theorem baseResidue_C (r : Periodic k) : baseResidue k I (C r) = evalOne k r := by
  change constantCoeff (evalSeries k (closeHom (MvPowerSeries.C r : Coeff k I))) = _
  rw [closeConst,evalSeries,MvPowerSeries.map_C,constantCoeff_C]
  rfl

theorem baseResidue_cut (i : Option I) (x : Coeff k I) :
    baseResidue k I (cutLine k i x) = baseResidue k I x := by
  have van (j : I ⊕ I) : (baseResidue k I).comp (cutLine k i) (X j) = 0 := by
    rw [RingHom.comp_apply]
    cases j with
    | inl j =>
      change baseResidue k I (cutLine k i (z j)) = 0
      rw [cut_z]
      split_ifs
      · exact baseResidue_X _
      · exact map_zero _
    | inr j =>
      change baseResidue k I (cutLine k i (y j)) = 0
      rw [cut_y,map_zero]
  change (baseResidue k I).comp (cutLine k i) x = _
  rw [Flow.test_origin _ van x,Flow.test_origin _ (baseResidue_X (k:=k)) x,RingHom.comp_apply]
  cases i with
  | none => rw [cutLine,FormalCoordinateErasure.erase_C]
  | some j =>
    rw [cutLine,RingHom.comp_apply,FormalCoordinateErasure.erase_C,MvPowerSeries.map_C,
      RingHom.comp_apply,baseResidue_C,baseResidue_C]
    exact (evalOne k).commutes _
#print axioms line_regular
#print axioms baseResidue_cut
end HigherReconstruction.Characteristic.K
