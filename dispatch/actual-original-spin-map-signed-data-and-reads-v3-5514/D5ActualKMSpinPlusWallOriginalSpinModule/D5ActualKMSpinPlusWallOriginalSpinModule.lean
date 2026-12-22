import D5ActualKMSpinPlusWallOriginalSpinModuleData

/-! The normalized modules and literal signed ideals on the same
original central ring. Faithful reading and cancellation are explicit
arguments; they are not hidden behind section-variable inference. -/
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

def originalD5SpinPlusNormalizedModule_equiv
    (inj : Function.Injective f)
    (cancel : Function.Injective (fun x : B => spinPlus a b j * x)) :
    letI := originalD5SpinAlgebra K i hi
    originalD5SpinPlusNormalizedModule K i hi ≃ₗ[Q] originalD5SpinPlusIdeal K (i := i) := by
  letI := originalD5SpinAlgebra K i hi
  exact spinTwoGeneratedLinearEquiv (R := Q) (S := B) (spinPlus a b j)
    ((j * h) * spinMinus a b j) (h * ((a * b) * spinPlus a b j))
    (q (X Chart.Axis.z)) (originalD5SpinPlusGenerator K i) inj cancel
    (originalD5SpinPlusNormalized_z K i hi) (originalD5SpinPlusNormalized_generator K i hi)

theorem originalD5SpinPlusNormalizedModule_equiv_read
    (inj : Function.Injective f)
    (cancel : Function.Injective (fun x : B => spinPlus a b j * x))
    (x : originalD5SpinPlusNormalizedModule K i hi) :
    f ((originalD5SpinPlusNormalizedModule_equiv K i hi inj cancel x) : Q) =
      spinPlus a b j * (x : B) := by
  letI := originalD5SpinAlgebra K i hi
  exact spinTwoGeneratedLinearEquiv_reads (R := Q) (S := B) (spinPlus a b j)
    ((j * h) * spinMinus a b j) (h * ((a * b) * spinPlus a b j))
    (q (X Chart.Axis.z)) (originalD5SpinPlusGenerator K i) inj cancel
    (originalD5SpinPlusNormalized_z K i hi) (originalD5SpinPlusNormalized_generator K i hi) x

def originalD5SpinMinusNormalizedModule_equiv
    (inj : Function.Injective f)
    (cancel : Function.Injective (fun x : B => spinMinus a b j * x)) :
    letI := originalD5SpinAlgebra K i hi
    originalD5SpinMinusNormalizedModule K i hi ≃ₗ[Q] originalD5SpinMinusIdeal K (i := i) := by
  letI := originalD5SpinAlgebra K i hi
  exact spinTwoGeneratedLinearEquiv (R := Q) (S := B) (spinMinus a b j)
    ((j * h) * spinPlus a b j) (h * ((a * b) * spinMinus a b j))
    (q (X Chart.Axis.z)) (originalD5SpinMinusGenerator K i) inj cancel
    (originalD5SpinMinusNormalized_z K i hi) (originalD5SpinMinusNormalized_generator K i hi)

theorem originalD5SpinMinusNormalizedModule_equiv_read
    (inj : Function.Injective f)
    (cancel : Function.Injective (fun x : B => spinMinus a b j * x))
    (x : originalD5SpinMinusNormalizedModule K i hi) :
    f ((originalD5SpinMinusNormalizedModule_equiv K i hi inj cancel x) : Q) =
      spinMinus a b j * (x : B) := by
  letI := originalD5SpinAlgebra K i hi
  exact spinTwoGeneratedLinearEquiv_reads (R := Q) (S := B) (spinMinus a b j)
    ((j * h) * spinPlus a b j) (h * ((a * b) * spinMinus a b j))
    (q (X Chart.Axis.z)) (originalD5SpinMinusGenerator K i) inj cancel
    (originalD5SpinMinusNormalized_z K i hi) (originalD5SpinMinusNormalized_generator K i hi) x

#print axioms originalD5SpinPlusNormalizedModule_equiv_read
#print axioms originalD5SpinMinusNormalizedModule_equiv_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
