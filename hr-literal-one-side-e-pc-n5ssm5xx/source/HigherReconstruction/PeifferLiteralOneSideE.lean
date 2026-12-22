import HigherReconstruction.PeifferChosenCentreSeries
import HigherReconstruction.PeifferActualCentralQuotient
import HigherReconstruction.PeifferIntrinsicCentreFraction

/-!
One actual H⁰Q side of the literal central-localisation comparison: read
the same quotient class through the stable identification and the
existing canonical coefficient chart.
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

variable {k T M : Type u} [Field k] [CommRing T] [Algebra k T]
  [IsLocalRing T] [IsNoetherianRing T] [IsDomain T]
  [IsAdicComplete (maximalIdeal T) T]
  [AddCommGroup M] [Module T M] [Module k M] [IsScalarTower k T M] [Module.Finite T M]

local notation "S" => Stable T M
local notation "Q₀" => Corner.A (C T M) k
local notation "Z" => Subalgebra.center T (Stable T M)

private abbrev oneSideSource (A : Order k T M) := Standard.source k A.locus.generator A.res

private def centreActual : Algebra Z Q₀ :=
  ((actual k).toRingHom.comp (Subalgebra.center T S).val.toRingHom).toAlgebra'
    (by
      intro z x
      obtain ⟨y,rfl⟩ := (actual k).surjective x
      change actual k z.val * actual k y = actual k y * actual k z.val
      rw [← map_mul,← map_mul,(Subalgebra.mem_center_iff.mp z.property y).symm])

def literalOwnDenom (A : Order k T M) : Z :=
  letI := parameterAlgebra k Z (literalParameter A).ht
  algebraMap (O k) Z (X : O k)

abbrev LiteralSameRadical (A : Order k T M) (g : Z) :=
  letI := parameterAlgebra k Z (literalParameter A).ht
  (Ideal.span {algebraMap (O k) Z (X : O k)}).radical = (Ideal.span {g}).radical

private def denomPower (g : Z) (n : ℕ) : Submonoid.powers g := ⟨g^n,⟨n,rfl⟩⟩

def literalOrdinaryFraction (A : Order k T M) (g : Z) (n : ℕ) (x : Q₀) :=
  letI := parameterAlgebra k Z (literalParameter A).ht
  letI := centreActual (k:=k) (T:=T) (M:=M)
  letI := Module.compHom Q₀ (algebraMap (O k) Z)
  letI : IsScalarTower (O k) Z Q₀ := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  centralFraction (k:=k) g x (denomPower g n)

def literalStableFraction (A : Order k T M) (g : Z) (n : ℕ) (x : S) :=
  letI := parameterAlgebra k Z (literalParameter A).ht
  letI := literalStableCentre (T:=T) (M:=M)
  letI := parameterAlgebra k S (literalParameter A).ht
  letI : IsScalarTower (O k) Z S := IsScalarTower.of_algebraMap_smul (literalCentreSeries_apply A)
  centralFraction (k:=k) g x (denomPower g n)

def literalStableReading (A : Order k T M) (g : Z) (h : LiteralSameRadical A g) :=
  let p := literalParameter A
  letI := p.closed
  letI := parameterAlgebra k Z p.ht
  letI := literalStableCentre (T:=T) (M:=M)
  letI := parameterAlgebra k S p.ht
  letI := compatible (k:=k) (A:=S) p.ht
  letI : Module.Finite k (S ⧸ atX k S) := by rw [fibre_eq p.ht]; infer_instance
  letI : IsScalarTower (O k) Z S := IsScalarTower.of_algebraMap_smul (literalCentreSeries_apply A)
  let D := LocalizedModule (Submonoid.powers g) S
  letI := Module.compHom D (algebraMap (O k) Z)
  letI : IsScalarTower (O k) Z D := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f := LocalizedModule.mkLinearMap (Submonoid.powers g) S
  reducedPrincipalComparison g h f (literalChosenSeparated A)

def literalE (A : Order k T M) (g : Z) (h : LiteralSameRadical A g) :=
  (actualCentralQuotient (k:=k) (M:=M) (literalParameter A).ht g).symm.trans (literalStableReading A g h)

theorem literalE_fraction (A : Order k T M) (g : Z) (h : LiteralSameRadical A g) (n : ℕ) (x : S) :
    literalE A g h (literalOrdinaryFraction A g n (actual k x)) =
      literalStableReading A g h (literalStableFraction A g n x) := by
  change literalStableReading A g h
    ((actualCentralQuotient (k:=k) (M:=M) (literalParameter A).ht g).symm
      (literalOrdinaryFraction A g n (actual k x))) = _
  apply congrArg (literalStableReading A g h)
  apply (actualCentralQuotient (k:=k) (M:=M) (literalParameter A).ht g).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (actualCentralQuotient_fraction (k:=k) (literalParameter A).ht g x (denomPower g n)).symm

theorem literalE_own_slot (A : Order k T M) (n : ℕ) (x : S) :
    literalE A (literalOwnDenom A) rfl (literalOrdinaryFraction A (literalOwnDenom A) n (actual k x)) =
      Parameter.slot (k:=k) (R:=(oneSideSource A).R) n ((oneSideSource A).chart.q x) := by
  rw [literalE_fraction]
  let p := literalParameter A
  letI := p.closed
  letI := parameterAlgebra k Z p.ht
  letI := literalStableCentre (T:=T) (M:=M)
  letI := parameterAlgebra k S p.ht
  letI := compatible (k:=k) (A:=S) p.ht
  letI : Module.Finite k (S ⧸ atX k S) := by rw [fibre_eq p.ht]; infer_instance
  letI : IsScalarTower (O k) Z S := IsScalarTower.of_algebraMap_smul (literalCentreSeries_apply A)
  let g := literalOwnDenom A
  let D := LocalizedModule (Submonoid.powers g) S
  letI := Module.compHom D (algebraMap (O k) Z)
  letI : IsScalarTower (O k) Z D := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f := LocalizedModule.mkLinearMap (Submonoid.powers g) S
  have hg : (algebraMap (O k) Z (X : O k)) ^ (1 : ℕ) = g * (1 : Z) := by
    simp only [pow_one,mul_one] <;> rfl
  simpa only [one_mul,one_pow,one_smul] using
    (reducedPrincipalComparison_fraction g rfl f (literalChosenSeparated A) hg n x)


#print axioms literalE_fraction
#print axioms literalE_own_slot
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order
