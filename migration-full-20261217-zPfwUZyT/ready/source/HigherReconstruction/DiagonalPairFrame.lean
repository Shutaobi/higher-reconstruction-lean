import HigherReconstruction.DiagonalRightProbe
import HigherReconstruction.DiagonalOptionFrame
import HigherReconstruction.DiagonalResidueProbe

/-!
# A homogeneous frame for the mixed point Y

Index (i,j) is a target row and source column. The ordered frame gives
the shift of the selected coefficient without any dimension argument.
-/

namespace HigherReconstruction.DiagonalPoint
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal DiagonalWeights DiagonalMixed DiagonalCurved
open DiagonalExterior DiagonalRect DiagonalResidue ExteriorFiniteBasis
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
    {F : MvPowerSeries I (Periodic k)} {b : I → MvPowerSeries I (Periodic k)}
    (hb : Splits F b)

theorem end_coords {R B N : Type*} [CommRing R] [Fintype B] [DecidableEq B]
    [AddCommGroup N] [Module R N] (d : Module.Basis B R N) (f : Module.End R N) (i j : B) :
    (d.linearMap d).repr f (i,j) = d.repr (f (d j)) i := by
  rw [Module.Basis.linearMap_repr_apply]
  simp [Matrix.stdBasis, LinearMap.toMatrix_apply]

def pairFrame : Frame (pair hb) where
  idx := Leg I × Leg I
  b := by
    classical
    exact (exteriorPiBasis (S k I) I).linearMap (exteriorPiBasis (S k I) I)
  w ij := len I ij.1 - len I ij.2
  grade n := by
    classical
    apply Submodule.ext
    intro f
    constructor
    · intro hf
      rintro ⟨i,j⟩
      rw [end_coords]
      change Mono (n+(len I i-len I j)) _
      rw [← add_sub_assoc]
      exact hf i j
    · intro hf i j
      have h := hf (i,j)
      rw [end_coords] at h
      change Mono (n+(len I i-len I j)) _ at h
      rw [← add_sub_assoc] at h
      exact h

abbrev floorIdx (I : Type*) [Fintype I] := vacuum (Fintype.card I)
abbrev ceilIdx (I : Type*) [Fintype I] := summit (Fintype.card I)
abbrev corner (I : Type*) [Fintype I] : Leg I × Leg I := (floorIdx I,ceilIdx I)
abbrev offset (I : Type*) [Fintype I] : ℤ := -(Fintype.card I : ℤ)

theorem corner_degree : (pairFrame hb).w (corner I) = offset I := by
  change weight _ (vacuum _) - weight _ (summit _) = _
  rw [vacuum_weight,summit_weight,zero_sub]

theorem pair_test (f : End (Coeff k I) I) (i j : Leg I) :
    test (pairFrame hb) (i,j) f =
      modI k I ((exteriorPiBasis (S k I) I).repr (f (exteriorPiBasis (S k I) I j)) i) := by
  classical
  rw [test_apply]
  exact congrArg (modI k I) (end_coords _ f i j)

def probe : DiagonalRight.Probe (Coeff k I) (period * put (difference F)) where
  space := End (Coeff k I) I
  obj := pair hb
  frame := pairFrame hb

#print axioms pairFrame
#print axioms corner_degree
#print axioms pair_test
#print axioms probe
end
end HigherReconstruction.DiagonalPoint
