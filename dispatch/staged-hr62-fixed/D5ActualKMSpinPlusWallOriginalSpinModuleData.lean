import D5ActualCentralMcKayD5SpinTwoGeneratedModule
import D5ActualCentralMcKayD5OriginalSpinIdeals

/-! Isolate the original central ring scalar and its four signed
generator multiplications before constructing the linear equivalences. -/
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

theorem originalD5SpinPlusNormalized_z :
    f (q (X Chart.Axis.z)) = spinPlus a b j * ((j * h) * spinMinus a b j) := by
  rw [originalD5DuValMcKayRead_z_spin_product K i hi]
  ring

theorem originalD5SpinPlusNormalized_generator :
    f (originalD5SpinPlusGenerator K i) = spinPlus a b j * (h * ((a * b) * spinPlus a b j)) := by
  rw [originalD5DuValMcKayRead_spinPlus K i hi]
  ring

theorem originalD5SpinMinusNormalized_z :
    f (q (X Chart.Axis.z)) = spinMinus a b j * ((j * h) * spinPlus a b j) := by
  rw [originalD5DuValMcKayRead_z_spin_product K i hi]
  ring

theorem originalD5SpinMinusNormalized_generator :
    f (originalD5SpinMinusGenerator K i) = spinMinus a b j * (h * ((a * b) * spinMinus a b j)) := by
  rw [originalD5DuValMcKayRead_spinMinus K i hi]
  ring

#print axioms originalD5SpinPlusNormalized_z
#print axioms originalD5SpinPlusNormalized_generator
#print axioms originalD5SpinMinusNormalized_z
#print axioms originalD5SpinMinusNormalized_generator
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
