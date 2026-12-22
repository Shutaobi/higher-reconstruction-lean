import HigherReconstruction.DiagonalActionUnit

/-! # The restricted B really has its original k-linear structure -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
open DiagonalTensor
open DiagonalDGA DiagonalEnriched DiagonalComparison DiagonalClasses DiagonalEnd DiagonalResidue
variable {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalAction
variable {n : ℤ}


abbrev flatB (b : I → P k I) := DiagonalTensor.forget (constantMap k I) (B b)

theorem baseSpec_k (c : k) :
    baseSpec (constantMap k I c) = MvPowerSeries.C c := by
  rw [← insert_constant Side.first,Side.spec_insert]

def unbase (b : I → P k I) : Chain (flatB b) (ordinaryK b) where
  app n := {
    toFun x := x
    map_add' _ _ := rfl
    map_smul' c x := by
      change baseSpec (constantMap k I c) • (show rows k I n from x) =
        (MvPowerSeries.C c : P k I) • (show rows k I n from x)
      rw [baseSpec_k] }
  comm _ _ := rfl

theorem unbase_quasi (b : I → P k I) : Quasi (unbase b) := by
  constructor
  · intro n y hy
    exact ⟨y,hy,0,by rw [map_zero,add_zero]; rfl⟩
  · rintro n x _ ⟨w,hw⟩
    exact ⟨w,hw⟩

#print axioms unbase
#print axioms unbase_quasi
end
end HigherReconstruction.DiagonalOrdinary
