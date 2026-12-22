import HigherReconstruction.PeifferTransportedRadical
import HigherReconstruction.PeifferActualCentralQuotient
import HigherReconstruction.PeifferIntrinsicCentreFraction
import HigherReconstruction.PeifferIntrinsicRelabel

/-!
The specified isomorphism of the two actual ordinary H⁰ algebras acts on
the literal central localization quotients used by the full dual. This
consumer proves the fraction square from the accepted maps; the square
is not supplied as an input.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order

open ResidueDual ResidueDual.Series FiniteQuotient FiniteQuotient.Standard
open PowerSeries IsLocalRing FixedPhi.Ordinary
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

local notation "S" => Stable T M
local notation "Q₀" => (C T M).A k
local notation "Z" => Subalgebra.center T (Stable T M)

private abbrev sourcePack (A : Order k T M) := Standard.source k A.locus.generator A.res
private abbrev targetPack (A : Order k T M) := Standard.target k A.locus.generator A.res
private abbrev param (A : Order k T M) := chooseParameter A.res (Standard.stableDim k A.locus.generator)

private def centreStable : Algebra Z S :=
  (Subalgebra.center T S).val.toRingHom.toAlgebra'
    (fun z x => (Subalgebra.mem_center_iff.mp z.property x).symm)

private def centreActual : Algebra Z Q₀ :=
  ((actual k).toRingHom.comp (Subalgebra.center T S).val.toRingHom).toAlgebra'
    (by
      intro z x
      obtain ⟨y,rfl⟩ := (actual k).surjective x
      change actual k z.val * actual k y = actual k y * actual k z.val
      rw [← map_mul,← map_mul,(Subalgebra.mem_center_iff.mp z.property y).symm])

private def separated (A : Order k T M) :=
  let p := param A
  letI := p.closed
  letI := parameterAlgebra k S p.ht
  letI := compatible (k:=k) (A:=S) p.ht
  letI : Module.Finite k (S ⧸ atX k S) := by rw [fibre_eq p.ht]; infer_instance
  letI := CompletedBarFiniteAdic.finite_complete_maximal (R:=T) S
  separated_of_base (maximalIdeal T) p.t p.ht (scalar_X (k:=k) (A:=S) p.ht)

private def ownDenom (A : Order k T M) : Z :=
  letI := parameterAlgebra k Z (param A).ht
  algebraMap (O k) Z (X : O k)

private abbrev SameRadical (A : Order k T M) (g : Z) :=
  letI := parameterAlgebra k Z (param A).ht
  (Ideal.span {algebraMap (O k) Z (X : O k)}).radical = (Ideal.span {g}).radical

private def denomPower (g : Z) (n : ℕ) : Submonoid.powers g := ⟨g^n,⟨n,rfl⟩⟩

private def ordinaryFraction (A : Order k T M) (g : Z) (n : ℕ) (x : Q₀) :=
  letI := parameterAlgebra k Z (param A).ht
  letI := centreActual (k:=k) (T:=T) (M:=M)
  letI := Module.compHom Q₀ (algebraMap (O k) Z)
  letI : IsScalarTower (O k) Z Q₀ := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  centralFraction (k:=k) g x (denomPower g n)

private def stableFraction (A : Order k T M) (g : Z) (n : ℕ) (x : S) :=
  letI := parameterAlgebra k Z (param A).ht
  letI := centreStable (T:=T) (M:=M)
  letI := parameterAlgebra k S (param A).ht
  letI : IsScalarTower (O k) Z S := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  centralFraction (k:=k) g x (denomPower g n)

private def stableReading (A : Order k T M) (g : Z) (h : SameRadical A g) :=
  let p := param A
  letI := p.closed
  letI := parameterAlgebra k Z p.ht
  letI := centreStable (T:=T) (M:=M)
  letI := parameterAlgebra k S p.ht
  letI := compatible (k:=k) (A:=S) p.ht
  letI : Module.Finite k (S ⧸ atX k S) := by rw [fibre_eq p.ht]; infer_instance
  letI : IsScalarTower (O k) Z S := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let D := LocalizedModule (Submonoid.powers g) S
  letI := Module.compHom D (algebraMap (O k) Z)
  letI : IsScalarTower (O k) Z D := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f := LocalizedModule.mkLinearMap (Submonoid.powers g) S
  reducedPrincipalComparison g h f (separated A)

private def E (A : Order k T M) (g : Z) (h : SameRadical A g) :=
  (actualCentralQuotient (k:=k) (M:=M) (param A).ht g).symm.trans (stableReading A g h)

private theorem E_fraction (A : Order k T M) (g : Z) (h : SameRadical A g) (n : ℕ) (x : S) :
    E A g h (ordinaryFraction A g n (actual k x)) =
      stableReading A g h (stableFraction A g n x) := by
  change stableReading A g h
    ((actualCentralQuotient (k:=k) (M:=M) (param A).ht g).symm
      (ordinaryFraction A g n (actual k x))) = _
  apply congrArg (stableReading A g h)
  apply (actualCentralQuotient (k:=k) (M:=M) (param A).ht g).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (actualCentralQuotient_fraction (k:=k) (param A).ht g x (denomPower g n)).symm

private theorem own_slot (A : Order k T M) (n : ℕ) (x : S) :
    E A (ownDenom A) rfl (ordinaryFraction A (ownDenom A) n (actual k x)) =
      Parameter.slot (k:=k) (R:=(sourcePack A).R) n ((sourcePack A).chart.q x) := by
  rw [E_fraction]
  let p := param A
  letI := p.closed
  letI := parameterAlgebra k Z p.ht
  letI := centreStable (T:=T) (M:=M)
  letI := parameterAlgebra k S p.ht
  letI := compatible (k:=k) (A:=S) p.ht
  letI : Module.Finite k (S ⧸ atX k S) := by rw [fibre_eq p.ht]; infer_instance
  letI : IsScalarTower (O k) Z S := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let g := ownDenom A
  let D := LocalizedModule (Submonoid.powers g) S
  letI := Module.compHom D (algebraMap (O k) Z)
  letI : IsScalarTower (O k) Z D := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f := LocalizedModule.mkLinearMap (Submonoid.powers g) S
  have hg : (algebraMap (O k) Z (X : O k)) ^ (1 : ℕ) = g * (1 : Z) := by
    simp only [pow_one,mul_one] <;> rfl
  simpa only [one_mul,one_pow,one_smul] using
    (reducedPrincipalComparison_fraction g rfl f (separated A) hg n x)

end OneSide

section TwoSides
variable {k T U M N : Type u} [Field k] [CommRing T] [CommRing U]
  [Algebra k T] [Algebra k U] [IsLocalRing T] [IsLocalRing U]
  [IsNoetherianRing T] [IsNoetherianRing U] [IsDomain T] [IsDomain U]
  [IsAdicComplete (maximalIdeal T) T] [IsAdicComplete (maximalIdeal U) U]
  [AddCommGroup M] [AddCommGroup N] [Module T M] [Module U N]
  [Module k M] [Module k N] [IsScalarTower k T M] [IsScalarTower k U N]
  [Module.Finite T M] [Module.Finite U N]

local notation "S" => Stable T M
local notation "D" => Stable U N
local notation "Q₁" => (C T M).A k
local notation "Q₂" => (C U N).A k
local notation "Z₂" => Subalgebra.center U (Stable U N)

variable (A : Order k T M) (B : Order k U N) (φ : Q₁ ≃ₐ[k] Q₂)

private abbrev stablePhi := ((actual (T:=T) (M:=M) k).trans φ).trans (actual (T:=U) (M:=N) k).symm

private def nextDenom : Z₂ := transportedDenominator (U:=U) (stablePhi φ) (param A).t

private theorem next_radical : SameRadical B (nextDenom A φ) := by
  let t := param A
  let b := param B
  letI := t.closed
  letI := b.closed
  exact transportedDenominator_radical t.ht b.ht (stablePhi φ)

private theorem next_slot (n : ℕ) (x : S) :
    E B (nextDenom A φ) (next_radical A B φ)
        (ordinaryFraction B (nextDenom A φ) n (actual k (stablePhi φ x))) =
      ((sourcePack A).chart.intrinsic (sourcePack B).chart (stablePhi φ)).loc
        (Parameter.slot (k:=k) (R:=(sourcePack A).R) n ((sourcePack A).chart.q x)) := by
  rw [E_fraction]
  let p := param B
  letI := p.closed
  letI := parameterAlgebra k Z₂ p.ht
  letI := centreStable (T:=U) (M:=N)
  letI := parameterAlgebra k D p.ht
  letI := compatible (k:=k) (A:=D) p.ht
  letI : Module.Finite k (D ⧸ atX k D) := by rw [fibre_eq p.ht]; infer_instance
  letI : IsScalarTower (O k) Z₂ D := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let g := nextDenom A φ
  let L := LocalizedModule (Submonoid.powers g) D
  letI := Module.compHom L (algebraMap (O k) Z₂)
  letI : IsScalarTower (O k) Z₂ L := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f := LocalizedModule.mkLinearMap (Submonoid.powers g) D
  let t := param A
  letI := t.closed
  have hg : algebraMap Z₂ D g = stablePhi φ ((sourcePack A).chart.g (X : O k)) :=
    transportedDenominator_construct t.ht (stablePhi φ)
  exact intrinsic_on_transported_fraction g (next_radical A B φ) f
    (sourcePack A).chart (stablePhi φ) (separated B) hg n x

/-- The same chosen denominator is transported by the prescribed ordinary map. -/
theorem prescribed_phi_actual_denominator :
    letI := centreActual (k:=k) (T:=U) (M:=N)
    algebraMap Z₂ Q₂ (nextDenom A φ) = φ (algebraMap T Q₁ (param A).t) := by
  change actual k (nextDenom A φ).val = _
  rw [nextDenom,transportedDenominator_val]
  change actual k ((actual (T:=U) (M:=N) k).symm
    (φ (actual k (algebraMap T S (param A).t)))) = _
  rw [AlgEquiv.apply_symm_apply]
  exact congrArg φ ((actualBase (T:=T) (M:=M) k).commutes (param A).t)

/-- Actual commutative localization square for the source central fraction. -/
theorem prescribed_phi_actual_fraction (n : ℕ) (x : Q₁) :
    ((targetPack A).chart.intrinsic (targetPack B).chart φ).loc
      (E A (ownDenom A) rfl (ordinaryFraction A (ownDenom A) n x)) =
      E B (nextDenom A φ) (next_radical A B φ)
        (ordinaryFraction B (nextDenom A φ) n (φ x)) := by
  obtain ⟨y,rfl⟩ := (actual (T:=T) (M:=M) k).surjective x
  have hφ : φ (actual k y) = actual k (stablePhi φ y) :=
    ((actual (T:=U) (M:=N) k).apply_symm_apply (φ (actual k y))).symm
  rw [hφ,own_slot,next_slot A B φ n y]
  exact relabel_intrinsic_loc_fixed (sourcePack A).chart (sourcePack B).chart
    (actual k) (actual k) φ (Parameter.slot (k:=k) (R:=(sourcePack A).R) n ((sourcePack A).chart.q y))

/-- Full-dual ordinary cochain transport evaluated on the actual H⁰Q₂ fraction. -/
theorem prescribed_phiSharp_actual_fraction
    (f : List Q₁ → Omega k (sourcePack A).R) (w : List Q₂) (n : ℕ) (x : Q₁) :
    Omega.unwrap (push ((targetPack A).chart.intrinsic (targetPack B).chart φ).change f w)
        (E B (nextDenom A φ) (next_radical A B φ)
          (ordinaryFraction B (nextDenom A φ) n (φ x))) =
      Omega.unwrap (f (w.map φ.symm))
        (E A (ownDenom A) rfl (ordinaryFraction A (ownDenom A) n x)) := by
  rw [(targetPack A).chart.phiSharp (targetPack B).chart φ f w,
    ← prescribed_phi_actual_fraction A B φ n x, LinearEquiv.symm_apply_apply]

#print axioms prescribed_phi_actual_denominator
#print axioms prescribed_phi_actual_fraction
#print axioms prescribed_phiSharp_actual_fraction
end TwoSides
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order
