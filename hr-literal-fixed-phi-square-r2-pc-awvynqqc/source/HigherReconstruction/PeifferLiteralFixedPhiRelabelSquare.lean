import HigherReconstruction.PeifferLiteralFixedPhiTransportSlot

/-!
Both sides are the exact ordinary H⁰Q models, with the same prescribed
algebra map and the two original chart choices. The proof uses the native
transported stable slot and then the established literal relabelling.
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

variable {k T U M N : Type u} [Field k] [CommRing T] [CommRing U]
  [Algebra k T] [Algebra k U] [IsLocalRing T] [IsLocalRing U]
  [IsNoetherianRing T] [IsNoetherianRing U] [IsDomain T] [IsDomain U]
  [IsAdicComplete (maximalIdeal T) T] [IsAdicComplete (maximalIdeal U) U]
  [AddCommGroup M] [AddCommGroup N] [Module T M] [Module U N]
  [Module k M] [Module k N] [IsScalarTower k T M] [IsScalarTower k U N]
  [Module.Finite T M] [Module.Finite U N]

local notation "Q₁" => Corner.A (C T M) k
local notation "Q₂" => Corner.A (C U N) k

private abbrev literalFixedTarget {V P : Type u} [CommRing V] [Algebra k V]
    [IsLocalRing V] [IsNoetherianRing V] [IsDomain V] [IsAdicComplete (maximalIdeal V) V]
    [AddCommGroup P] [Module V P] [Module k P] [IsScalarTower k V P] [Module.Finite V P]
    (A : Order k V P) := Standard.target k A.locus.generator A.res

theorem literalFixedActualFraction (A : Order k T M) (B : Order k U N) (φ : Q₁ ≃ₐ[k] Q₂)
    (n : ℕ) (x : Q₁) :
    ((literalFixedTarget A).chart.intrinsic (literalFixedTarget B).chart φ).loc
        (literalE A (literalOwnDenom A) rfl (literalOrdinaryFraction A (literalOwnDenom A) n x)) =
      literalE B (literalFixedNextDenom A φ) (literalFixedNextRadical A B φ)
        (literalOrdinaryFraction B (literalFixedNextDenom A φ) n (φ x)) := by
  let a := actual (T:=T) (M:=M) k
  let b := actual (T:=U) (M:=N) k
  let y : Stable T M := a.symm x
  have hy : a y = x := a.apply_symm_apply x
  let P := literalFixedTarget A
  let Q := literalFixedTarget B
  let F := literalFixedSource A
  let G := literalFixedSource B
  let ψ := literalFixedStablePhi φ
  let g := literalFixedNextDenom A φ
  let h := literalFixedNextRadical A B φ
  let ℓ := (P.chart.intrinsic Q.chart φ).loc
  let u := Parameter.slot (k:=k) (R:=F.R) n (F.chart.q y)
  let left : Q₁ → Principal k Q.R := fun q =>
    ℓ (literalE A (literalOwnDenom A) rfl
      (literalOrdinaryFraction A (literalOwnDenom A) n q))
  let right : Q₂ → Principal k Q.R := fun q =>
    literalE B g h (literalOrdinaryFraction B g n q)
  change left x = right (φ x)
  calc
    left x = left (a y) := congrArg left hy.symm
    _ = ℓ u := congrArg ℓ (literalE_own_slot A n y)
    _ = (F.chart.intrinsic G.chart ψ).loc u :=
      Parameter.relabel_intrinsic_loc_fixed F.chart G.chart a b φ u
    _ = literalStableReading B g h (literalStableFraction B g n (ψ y)) :=
      (literalFixedTransportSlot A B φ n y).symm
    _ = right (b (ψ y)) := (literalE_fraction B g h n (ψ y)).symm
    _ = right (φ (a y)) := congrArg right (literalFixedStablePhi_actual φ y)
    _ = right (φ x) := congrArg (fun q : Q₁ => right (φ q)) hy

#print axioms literalFixedActualFraction
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order
