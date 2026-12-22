import HigherReconstruction.DiagonalBRTVActualOriginalPeriodicNativeTest31
import HigherReconstruction.HHPeriodSupport

/-! The finite object predicate of the native original periodic Cat
uses exactly H⁰ of the original endomorphism complex, not raw chains
and not a different DG world. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {O : Type v} (T : Table.{u,u,v} k O)
local notation "C₀" => actualNativeTestPeriodicCat31 T
local notation "ℋ" => actualTableHOnly31 T
local notation "Δ" => actualNativeTestHGradedDist31 T

theorem nativeTestPeriodicFiniteEnd21 (X : O) :
    letI := actualTableRawSumCatEnriched31 ℋ Δ
    (C₀).FiniteEnd k X ↔ FiniteDimensional k (T.Hom X X 0) := by
  letI := actualTableRawSumCatEnriched31 ℋ Δ
  change FiniteDimensional k ((C₀).space k X X 0) ↔ FiniteDimensional k (T.Hom X X 0)
  let e := actualTablePeriodicHGradeEquiv31 T Δ X X 0
  constructor
  · intro h
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  · intro h
    exact Module.Finite.of_surjective e.toLinearMap e.surjective

#print axioms nativeTestPeriodicFiniteEnd21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
