import HigherReconstruction.PeifferLiteralOneSideE
import HigherReconstruction.PeifferTransportedRadical
import HigherReconstruction.PeifferIntrinsicRelabel

/-!
The same specified ordinary algebra isomorphism transports the actual
central denominator between the two native chosen-parameter charts.
This verification stops before reading a localization fraction.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order

open ResidueDual ResidueDual.Series FiniteQuotient FiniteQuotient.Standard
open PowerSeries IsLocalRing
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

section OneSide
variable {k T M : Type u} [Field k] [CommRing T] [Algebra k T]
  [IsLocalRing T] [IsNoetherianRing T] [IsDomain T]
  [IsAdicComplete (maximalIdeal T) T]
  [AddCommGroup M] [Module T M] [Module k M] [IsScalarTower k T M] [Module.Finite T M]

abbrev literalFixedSource (A : Order k T M) := Standard.source k A.locus.generator A.res


theorem literalOwnDenom_value (A : Order k T M) :
    (literalOwnDenom A).val = (literalFixedSource A).chart.g (X : O k) := by
  let t := literalParameter A
  letI := t.closed
  change algebraMap T (Stable T M) (evaluate t.ht (X : O k)) =
    (construct (k:=k) (A:=Stable T M) t.ht).chart.g (X : O k)
  exact (construct_scalar (k:=k) (A:=Stable T M) t.ht (X : O k)).symm

end OneSide

section TwoSides
variable {k T U M N : Type u} [Field k] [CommRing T] [CommRing U]
  [Algebra k T] [Algebra k U]
  [AddCommGroup M] [AddCommGroup N] [Module T M] [Module U N]
  [Module k M] [Module k N] [IsScalarTower k T M] [IsScalarTower k U N]

local notation "S" => Stable T M
local notation "D" => Stable U N
local notation "Q₁" => Corner.A (C T M) k
local notation "Q₂" => Corner.A (C U N) k
local notation "Z₂" => Subalgebra.center U (Stable U N)

abbrev literalFixedStablePhi (φ : Q₁ ≃ₐ[k] Q₂) : S ≃ₐ[k] D :=
  ((actual (T:=T) (M:=M) k).trans φ).trans (actual (T:=U) (M:=N) k).symm

theorem literalFixedStablePhi_actual (φ : Q₁ ≃ₐ[k] Q₂) (x : S) :
    actual (T:=U) (M:=N) k (literalFixedStablePhi φ x) = φ (actual (T:=T) (M:=M) k x) :=
  (actual (T:=U) (M:=N) k).apply_symm_apply _

variable [IsLocalRing T] [IsNoetherianRing T] [IsDomain T] [Module.Finite T M]
  [IsAdicComplete (maximalIdeal T) T]

def literalFixedNextDenom (A : Order k T M) (φ : Q₁ ≃ₐ[k] Q₂) : Z₂ :=
  transportedDenominator (U:=U) (literalFixedStablePhi φ) (literalParameter A).t

theorem literalFixedTransportMatches (A : Order k T M) (φ : Q₁ ≃ₐ[k] Q₂) :
    (literalFixedNextDenom A φ).val =
      literalFixedStablePhi φ ((literalFixedSource A).chart.g (X : O k)) := by
  let t := literalParameter A
  letI := t.closed
  exact transportedDenominator_construct t.ht (literalFixedStablePhi φ)

theorem literalFixedActualDenominator (A : Order k T M) (φ : Q₁ ≃ₐ[k] Q₂) :
    actual (T:=U) (M:=N) k (literalFixedNextDenom A φ).val =
      φ (actual (T:=T) (M:=M) k (literalOwnDenom A).val) := by
  calc
    _ = actual (T:=U) (M:=N) k (literalFixedStablePhi φ ((literalFixedSource A).chart.g (X : O k))) :=
      congrArg (actual (T:=U) (M:=N) k) (literalFixedTransportMatches A φ)
    _ = φ (actual (T:=T) (M:=M) k ((literalFixedSource A).chart.g (X : O k))) :=
      literalFixedStablePhi_actual φ _
    _ = _ := congrArg (fun y : S => φ (actual (T:=T) (M:=M) k y)) (literalOwnDenom_value A).symm

variable [IsLocalRing U] [IsNoetherianRing U] [IsDomain U] [Module.Finite U N]
  [IsAdicComplete (maximalIdeal U) U]

theorem literalFixedNextRadical (A : Order k T M) (B : Order k U N) (φ : Q₁ ≃ₐ[k] Q₂) :
    LiteralSameRadical B (literalFixedNextDenom A φ) := by
  let t := literalParameter A
  let b := literalParameter B
  letI := t.closed
  letI := b.closed
  exact transportedDenominator_radical t.ht b.ht (literalFixedStablePhi φ)

#print axioms literalOwnDenom_value
#print axioms literalFixedActualDenominator
#print axioms literalFixedNextRadical
end TwoSides
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order
