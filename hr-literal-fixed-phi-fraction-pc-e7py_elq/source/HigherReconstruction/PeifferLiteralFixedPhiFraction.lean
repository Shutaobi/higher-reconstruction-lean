import HigherReconstruction.PeifferLiteralOneSideE
import HigherReconstruction.PeifferTransportedRadical
import HigherReconstruction.PeifferIntrinsicRelabel

/-!
The same specified ordinary algebra isomorphism transports the actual
central denominator and every fraction. Both reads use their native
chosen parameter charts on the ordinary H⁰Q side.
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

private abbrev fixedSource (A : Order k T M) := Standard.source k A.locus.generator A.res
private abbrev fixedTarget (A : Order k T M) := Standard.target k A.locus.generator A.res

theorem literalOwnDenom_value (A : Order k T M) :
    (literalOwnDenom A).val = (fixedSource A).chart.g (X : O k) := by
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

private abbrev fixedStablePhi (φ : Q₁ ≃ₐ[k] Q₂) : S ≃ₐ[k] D :=
  ((actual (T:=T) (M:=M) k).trans φ).trans (actual (T:=U) (M:=N) k).symm

private theorem actual_fixedStablePhi (φ : Q₁ ≃ₐ[k] Q₂) (x : S) :
    actual (T:=U) (M:=N) k (fixedStablePhi φ x) = φ (actual (T:=T) (M:=M) k x) :=
  (actual (T:=U) (M:=N) k).apply_symm_apply _

variable [IsLocalRing T] [IsNoetherianRing T] [IsDomain T] [Module.Finite T M]
  [IsAdicComplete (maximalIdeal T) T]

def literalFixedNextDenom (A : Order k T M) (φ : Q₁ ≃ₐ[k] Q₂) : Z₂ :=
  transportedDenominator (U:=U) (fixedStablePhi φ) (literalParameter A).t

private theorem fixedTransportMatches (A : Order k T M) (φ : Q₁ ≃ₐ[k] Q₂) :
    (literalFixedNextDenom A φ).val =
      fixedStablePhi φ ((fixedSource A).chart.g (X : O k)) := by
  let t := literalParameter A
  letI := t.closed
  exact transportedDenominator_construct t.ht (fixedStablePhi φ)

theorem literalFixedActualDenominator (A : Order k T M) (φ : Q₁ ≃ₐ[k] Q₂) :
    actual (T:=U) (M:=N) k (literalFixedNextDenom A φ).val =
      φ (actual (T:=T) (M:=M) k (literalOwnDenom A).val) := by
  calc
    _ = actual (T:=U) (M:=N) k (fixedStablePhi φ ((fixedSource A).chart.g (X : O k))) :=
      congrArg (actual (T:=U) (M:=N) k) (fixedTransportMatches A φ)
    _ = φ (actual (T:=T) (M:=M) k ((fixedSource A).chart.g (X : O k))) :=
      actual_fixedStablePhi φ _
    _ = _ := congrArg (fun y : S => φ (actual (T:=T) (M:=M) k y)) (literalOwnDenom_value A).symm

variable [IsLocalRing U] [IsNoetherianRing U] [IsDomain U] [Module.Finite U N]
  [IsAdicComplete (maximalIdeal U) U]

theorem literalFixedNextRadical (A : Order k T M) (B : Order k U N) (φ : Q₁ ≃ₐ[k] Q₂) :
    LiteralSameRadical B (literalFixedNextDenom A φ) := by
  let t := literalParameter A
  let b := literalParameter B
  letI := t.closed
  letI := b.closed
  exact transportedDenominator_radical t.ht b.ht (fixedStablePhi φ)

private theorem fixedTransportSlot (A : Order k T M) (B : Order k U N) (φ : Q₁ ≃ₐ[k] Q₂)
    (n : ℕ) (x : S) :
    literalE B (literalFixedNextDenom A φ) (literalFixedNextRadical A B φ)
        (literalOrdinaryFraction B (literalFixedNextDenom A φ) n (actual k (fixedStablePhi φ x))) =
      ((fixedSource A).chart.intrinsic (fixedSource B).chart (fixedStablePhi φ)).loc
        (Parameter.slot (k:=k) (R:=(fixedSource A).R) n ((fixedSource A).chart.q x)) := by
  rw [literalE_fraction]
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
  have hg : algebraMap Z₂ D g = fixedStablePhi φ ((fixedSource A).chart.g (X : O k)) :=
    fixedTransportMatches A φ
  exact intrinsic_on_transported_fraction g (literalFixedNextRadical A B φ) f
    (fixedSource A).chart (fixedStablePhi φ) (literalChosenSeparated B) hg n x

/-- The native ordinary principal-parts map sends the actual source fraction
to the fraction with both numerator and central denominator transported by the specified map. -/
theorem literalFixedActualFraction (A : Order k T M) (B : Order k U N) (φ : Q₁ ≃ₐ[k] Q₂)
    (n : ℕ) (x : Q₁) :
    ((fixedTarget A).chart.intrinsic (fixedTarget B).chart φ).loc
        (literalE A (literalOwnDenom A) rfl (literalOrdinaryFraction A (literalOwnDenom A) n x)) =
      literalE B (literalFixedNextDenom A φ) (literalFixedNextRadical A B φ)
        (literalOrdinaryFraction B (literalFixedNextDenom A φ) n (φ x)) := by
  obtain ⟨y,rfl⟩ := (actual (T:=T) (M:=M) k).surjective x
  rw [← actual_fixedStablePhi φ y,literalE_own_slot]
  exact (Parameter.relabel_intrinsic_loc_fixed (fixedSource A).chart (fixedSource B).chart
    (actual (T:=T) (M:=M) k) (actual (T:=U) (M:=N) k) φ
    (Parameter.slot (k:=k) (R:=(fixedSource A).R) n ((fixedSource A).chart.q y))).trans
      (fixedTransportSlot A B φ n y).symm

#print axioms literalOwnDenom_value
#print axioms literalFixedActualDenominator
#print axioms literalFixedNextRadical
#print axioms literalFixedActualFraction
end TwoSides
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order
