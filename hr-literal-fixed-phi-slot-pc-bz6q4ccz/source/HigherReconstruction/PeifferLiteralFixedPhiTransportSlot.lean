import HigherReconstruction.PeifferLiteralFixedPhiDenominator

/-!
This leaf keeps the exact chosen parameter and centre action of the
two actual ordinary models. The only action below is the native stable
reading on the transported fraction, before relabelling it back.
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

local notation "S" => Stable T M
local notation "D" => Stable U N
local notation "Q₁" => Corner.A (C T M) k
local notation "Q₂" => Corner.A (C U N) k
local notation "Z₂" => Subalgebra.center U (Stable U N)

theorem literalFixedTransportSlot (A : Order k T M) (B : Order k U N) (φ : Q₁ ≃ₐ[k] Q₂)
    (n : ℕ) (x : S) :
    literalStableReading B (literalFixedNextDenom A φ) (literalFixedNextRadical A B φ)
        (literalStableFraction B (literalFixedNextDenom A φ) n (literalFixedStablePhi φ x)) =
      ((literalFixedSource A).chart.intrinsic (literalFixedSource B).chart (literalFixedStablePhi φ)).loc
        (Parameter.slot (k:=k) (R:=(literalFixedSource A).R) n ((literalFixedSource A).chart.q x)) := by
  let p := literalParameter B
  letI := p.closed
  letI := parameterAlgebra k Z₂ p.ht
  letI := literalStableCentre (T:=U) (M:=N)
  letI := parameterAlgebra k D p.ht
  letI := compatible (k:=k) (A:=D) p.ht
  letI : Module.Finite k (D ⧸ atX k D) := by rw [fibre_eq p.ht]; infer_instance
  letI : IsScalarTower (O k) Z₂ D := IsScalarTower.of_algebraMap_smul (literalCentreSeries_apply B)
  let g := literalFixedNextDenom A φ
  let L := LocalizedModule (Submonoid.powers g) D
  letI := Module.compHom L (algebraMap (O k) Z₂)
  letI : IsScalarTower (O k) Z₂ L := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f := LocalizedModule.mkLinearMap (Submonoid.powers g) D
  have hg : algebraMap Z₂ D g = literalFixedStablePhi φ ((literalFixedSource A).chart.g (X : O k)) :=
    literalFixedTransportMatches A φ
  have hchart : (literalFixedSource B).chart = build (literalChosenSeparated B) :=
    literalChosenChart_eq_build B
  rw [hchart]
  exact intrinsic_on_transported_fraction g (literalFixedNextRadical A B φ) f
    (literalFixedSource A).chart (literalFixedStablePhi φ) (literalChosenSeparated B) hg n x

#print axioms literalFixedTransportSlot
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order
