import HigherReconstruction.DiagonalBRTVRegular
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! The coefficientwise map between the two literal completed rings,
and the algebra instance actually used by the native flat comparison.
The same coordinate ideals extend to the same coordinate ideals. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian FormalCoordinateErasure Characteristic.K.HExt.Polar
universe u v w
variable (k : Type u) (K : Type v) (I : Type w) [Field k] [Field K] [Algebra k K]

abbrev originalCompletedCoefficientMap21 : P k I →+* P K I :=
  MvPowerSeries.map (σ:=I) (algebraMap k K)

def originalCompletedCoefficientAlgebra21 : Algebra (P k I) (P K I) :=
  (originalCompletedCoefficientMap21 k K I).toAlgebra

theorem originalCompletedCoefficientAlgebra_map21 :
    letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
    algebraMap (P k I) (P K I) = originalCompletedCoefficientMap21 k K I := rfl

theorem originalCompletedCoefficientAlgebra_smul21 (a : P k I) (b : P K I) :
    letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
    a • b = originalCompletedCoefficientMap21 k K I a * b := rfl

theorem originalCompletedCoefficientMap_X21 (i : I) :
    originalCompletedCoefficientMap21 k K I (MvPowerSeries.X i) = MvPowerSeries.X i :=
  MvPowerSeries.map_X (algebraMap k K) i

theorem originalCompletedCoefficientMap_ideal21 (s : Finset I) :
    Ideal.map (originalCompletedCoefficientMap21 k K I) (coordinateIdeal (R:=k) s) =
      coordinateIdeal (R:=K) s := by
  simp only [coordinateIdeal,Ideal.map_span]
  apply congrArg (Ideal.span : Set (P K I) → Ideal (P K I))
  ext x
  constructor
  · rintro ⟨y,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,(originalCompletedCoefficientMap_X21 k K I i).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨MvPowerSeries.X i,⟨i,hi,rfl⟩,originalCompletedCoefficientMap_X21 k K I i⟩

variable [Fintype I]

theorem originalCompletedCoefficientMap_maximal21 :
    Ideal.map (originalCompletedCoefficientMap21 k K I) (IsLocalRing.maximalIdeal (P k I)) =
      IsLocalRing.maximalIdeal (P K I) := by
  classical
  rw [← (BRTV.parameters k I).generate,← (BRTV.parameters K I).generate]
  exact originalCompletedCoefficientMap_ideal21 k K I (Finset.univ : Finset I)

theorem originalCompletedCoefficientMap_local21 :
    IsLocalHom (originalCompletedCoefficientMap21 k K I) :=
  ((IsLocalRing.local_hom_TFAE (originalCompletedCoefficientMap21 k K I)).out 2 0).mp
    (originalCompletedCoefficientMap_maximal21 k K I).le

theorem originalCompletedCoefficientMap_maximalPower21 (n : ℕ) :
    Ideal.map (originalCompletedCoefficientMap21 k K I) ((IsLocalRing.maximalIdeal (P k I))^n) =
      (IsLocalRing.maximalIdeal (P K I))^n := by
  rw [Ideal.map_pow,originalCompletedCoefficientMap_maximal21]

#print axioms originalCompletedCoefficientAlgebra_map21
#print axioms originalCompletedCoefficientAlgebra_smul21
#print axioms originalCompletedCoefficientMap_ideal21
#print axioms originalCompletedCoefficientMap_local21
#print axioms originalCompletedCoefficientMap_maximalPower21

end HigherReconstruction.PointRecovery.Morita.Z2
end
