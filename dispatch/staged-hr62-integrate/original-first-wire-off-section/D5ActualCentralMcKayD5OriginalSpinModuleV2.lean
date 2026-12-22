import D5ActualCentralMcKayD5SpinTwoGeneratedModule
import D5ActualCentralMcKayD5OriginalSpinIdeals

/-! An R-linear comparison on the actual central ring itself:
the two normalized spin generators become its literal signed ideal
by multiplying with the original spin factor. Faithfulness of the
formal invariant reader and the stated cancellation remain explicit.
No geometric summand is asserted to equal this formal eigenspace. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C X)
open HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
universe u
variable (K : Type u) [Field K] [CharZero K] (i : K) (hi : i ^ 2 = -1)
local notation "Q" => OriginalD5DuValRing K
local notation "B" => D5McKayUpperRing K
local notation "a" => (X false : D5McKayUpperRing K)
local notation "b" => (X true : D5McKayUpperRing K)
local notation "j" => (C i : D5McKayUpperRing K)
local notation "h" => (C (1 / 2 : K) : D5McKayUpperRing K)
local notation "q" => Ideal.Quotient.mk (originalD5DuValIdeal K)
local notation "f" => originalD5DuValMcKayRead K i hi

abbrev originalD5SpinAlgebra : Algebra Q B := RingHom.toAlgebra (originalD5DuValMcKayRead K i hi)

def originalD5SpinPlusNormalizedModule :
    letI := originalD5SpinAlgebra K i hi
    Submodule Q B :=
  letI := originalD5SpinAlgebra K i hi
  Submodule.span Q ({(j * h) * spinMinus a b j,
    h * ((a * b) * spinPlus a b j)} : Set B)

def originalD5SpinMinusNormalizedModule :
    letI := originalD5SpinAlgebra K i hi
    Submodule Q B :=
  letI := originalD5SpinAlgebra K i hi
  Submodule.span Q ({(j * h) * spinPlus a b j,
    h * ((a * b) * spinMinus a b j)} : Set B)

variable (inj : Function.Injective f)

def originalD5SpinPlusNormalizedModule_equiv
    (cancel : Function.Injective (fun v : B => spinPlus a b j * v)) :
    letI := originalD5SpinAlgebra K i hi
    originalD5SpinPlusNormalizedModule K i hi ≃ₗ[Q] originalD5SpinPlusIdeal K (i := i) := by
  letI := originalD5SpinAlgebra K i hi
  refine spinTwoGeneratedLinearEquiv (R := Q) (S := B) (spinPlus a b j)
    ((j * h) * spinMinus a b j) (h * ((a * b) * spinPlus a b j))
    (q (X Chart.Axis.z)) (originalD5SpinPlusGenerator K i) inj cancel ?_ ?_
  · change f (q (X Chart.Axis.z)) = _
    rw [originalD5DuValMcKayRead_z_spin_product K i hi]
    ring
  · change f (originalD5SpinPlusGenerator K i) = _
    rw [originalD5DuValMcKayRead_spinPlus K i hi]
    ring

def originalD5SpinMinusNormalizedModule_equiv
    (cancel : Function.Injective (fun v : B => spinMinus a b j * v)) :
    letI := originalD5SpinAlgebra K i hi
    originalD5SpinMinusNormalizedModule K i hi ≃ₗ[Q] originalD5SpinMinusIdeal K (i := i) := by
  letI := originalD5SpinAlgebra K i hi
  refine spinTwoGeneratedLinearEquiv (R := Q) (S := B) (spinMinus a b j)
    ((j * h) * spinPlus a b j) (h * ((a * b) * spinMinus a b j))
    (q (X Chart.Axis.z)) (originalD5SpinMinusGenerator K i) inj cancel ?_ ?_
  · change f (q (X Chart.Axis.z)) = _
    rw [originalD5DuValMcKayRead_z_spin_product K i hi]
    ring
  · change f (originalD5SpinMinusGenerator K i) = _
    rw [originalD5DuValMcKayRead_spinMinus K i hi]
    ring

theorem originalD5SpinPlusNormalizedModule_equiv_read
    (cancel : Function.Injective (fun v : B => spinPlus a b j * v))
    (v : originalD5SpinPlusNormalizedModule K i hi) :
    f ((originalD5SpinPlusNormalizedModule_equiv K i hi inj cancel v) : Q) =
      spinPlus a b j * (v : B) := by
  letI := originalD5SpinAlgebra K i hi
  unfold originalD5SpinPlusNormalizedModule_equiv
  apply spinTwoGeneratedLinearEquiv_reads

theorem originalD5SpinMinusNormalizedModule_equiv_read
    (cancel : Function.Injective (fun v : B => spinMinus a b j * v))
    (v : originalD5SpinMinusNormalizedModule K i hi) :
    f ((originalD5SpinMinusNormalizedModule_equiv K i hi inj cancel v) : Q) =
      spinMinus a b j * (v : B) := by
  letI := originalD5SpinAlgebra K i hi
  unfold originalD5SpinMinusNormalizedModule_equiv
  apply spinTwoGeneratedLinearEquiv_reads

#print axioms originalD5SpinPlusNormalizedModule_equiv_read
#print axioms originalD5SpinMinusNormalizedModule_equiv_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
