import HigherReconstruction.PaperJoins.Sec051OriginalMCMCanonicalParameterLD
import HigherReconstruction.PeifferFiniteLength
import HigherReconstruction.PeifferSemiLocal
import HigherReconstruction.JVArtin

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
  FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series

universe u
set_option maxHeartbeats 800000

/-- Work on the actual base of a faithful finite algebra. No domain, regularity
of t, nonzero algebra, local base, or surjection onto another centre is used. -/
theorem finiteFibreJacRadical51 (K Z A : Type u) [Field K] [CommRing Z] [Ring A]
    [Algebra K Z] [Algebra K A] [Algebra Z A] [IsScalarTower K Z A]
    [IsNoetherianRing Z] [Module.Finite Z A] (faith : Function.Injective (algebraMap Z A))
    (t : Z) (ht : t ∈ (⊥ : Ideal Z).jacobson)
    (closed : Module.Finite K (A ⧸ Series.fibre K A t)) :
    (Ideal.span ({t} : Set Z)).radical = (⊥ : Ideal Z).jacobson := by
  let N := LinearMap.range (LinearMap.lsmul Z A t)
  letI : Module.Finite K (A ⧸ N.restrictScalars K) := closed
  letI : Module.Finite K (A ⧸ N) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv K N)
  have ann : Module.annihilator Z A = ⊥ := by
    apply eq_bot_iff.mpr
    intro c hc
    have hc1 := (Module.mem_annihilator.mp hc) (1 : A)
    have e : algebraMap Z A c = 0 := by
      simpa only [Algebra.smul_def, mul_one] using hc1
    exact Ideal.mem_bot.mpr (faith (e.trans (map_zero _).symm))
  apply le_antisymm
  · exact (Ideal.isRadical_jacobson _).radical_le_iff.mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  · obtain ⟨n,kill⟩ := Series.finite_nil K (V:=A ⧸ N) (⊥ : Ideal Z).jacobson le_rfl
    intro c hc
    have vanish : N.mkQ (c^n • (1:A)) = 0 := by
      rw [map_smul]
      exact kill (N.mkQ (1:A)) (c^n) (Ideal.pow_mem_pow hc n)
    have mem : c^n • (1:A) ∈ N := (Submodule.Quotient.mk_eq_zero N).mp vanish
    obtain ⟨x,hx⟩ := mem
    have eq : algebraMap Z A (c^n) = t • x := by
      calc
        algebraMap Z A (c^n) = c^n • (1:A) := by rw [Algebra.smul_def,mul_one]
        _ = t • x := hx.symm
    have hc' : c^n ∈ (Ideal.span ({t} : Set Z)).radical := by
      simpa only [ann,bot_sup_eq] using (CechSupport.contract (R:=Z) (D:=A) eq)
    obtain ⟨m,hm⟩ := hc'
    exact ⟨n*m, by rw [pow_mul]; exact hm⟩

/-- The centre of the *unreduced* A. A finite fibre is taken in A, not in Z,
and the local ring is R, not its usually only semilocal centre. -/
theorem unreducedCentreRadical51 (K R A : Type u) [Field K] [CommRing R] [Ring A]
    [Algebra K R] [Algebra K A] [Algebra R A] [IsScalarTower K R A]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R A]
    (t : R) (ht : t ∈ maximalIdeal R) (closed : Module.Finite K (A ⧸ Series.fibre K A t)) :
    (Ideal.span ({algebraMap R (Subalgebra.center R A) t} : Set (Subalgebra.center R A))).radical =
      (⊥ : Ideal (Subalgebra.center R A)).jacobson := by
  let Z := Subalgebra.center R A
  letI : Algebra Z A := Z.val.toRingHom.toAlgebra' (fun z a =>
    ((Subalgebra.mem_center_iff.mp z.property) a).symm)
  letI : IsScalarTower R Z A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra K Z := ((algebraMap R Z).comp (algebraMap K R)).toAlgebra
  letI : IsScalarTower K Z A := IsScalarTower.of_algebraMap_eq (fun c => by
    change algebraMap K A c = algebraMap R A (algebraMap K R c)
    exact IsScalarTower.algebraMap_apply K R A c)
  letI : Module.Finite R Z := Module.Finite.of_injective Z.val.toLinearMap Subtype.val_injective
  letI : IsNoetherianRing Z := IsNoetherianRing.of_finite R Z
  letI : Module.Finite Z A := Module.Finite.of_restrictScalars_finite R Z A
  have htZ : algebraMap R Z t ∈ (⊥ : Ideal Z).jacobson := by
    apply Ideal.mem_sInf.mpr
    intro I hI
    have h := SemiLocal.residue_kills R Z (⟨I,hI.2⟩ : MaximalSpectrum Z) ht (1:Z)
    change t • (1:Z) ∈ I at h
    simpa only [Algebra.smul_def,mul_one] using h
  have same : Series.fibre K A (algebraMap R Z t) = Series.fibre K A t := by
    ext x
    change (∃ y : A, algebraMap R Z t • y = x) ↔ ∃ y : A, t • y = x
    simp only [IsScalarTower.algebraMap_smul]
  have closedZ : Module.Finite K (A ⧸ Series.fibre K A (algebraMap R Z t)) := by
    rw [same]
    exact closed
  exact finiteFibreJacRadical51 K Z A (fun _ _ e => Subtype.ext e) (algebraMap R Z t) htZ closedZ

attribute [local instance] Standard.stable_finite
variable {S R M : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [Algebra S R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (K : Type u) [Field K] [Algebra K R] [Module K M] [IsScalarTower K R M]
    [IsAdicComplete (maximalIdeal R) R]
    (h : Hyp S R) (p : Depth.Parameters S 4) (cm : Depth.AtLeast R (R × M) 3)
    (small : DimensionAtMostOne (singularPrimes R))
    (res : Function.Surjective (algebraMap K (R ⧸ maximalIdeal R)))

/-- Exactly the t already used by the full Matlis comparison for this M. -/
theorem originalMCMUnreducedCentreSupport51 :
    (Ideal.span ({algebraMap R (Subalgebra.center R (Stable R M))
      (originalMCMParameterLift51 K h p cm small res).t} :
        Set (Subalgebra.center R (Stable R M)))).radical =
      (⊥ : Ideal (Subalgebra.center R (Stable R M))).jacobson := by
  let L := originalMCMFreeLocus51 h p cm small
  let c := chooseParameter res (Standard.stableDim K L)
  exact unreducedCentreRadical51 K R (Stable R M) c.t c.ht c.closed

#print axioms finiteFibreJacRadical51
#print axioms unreducedCentreRadical51
#print axioms originalMCMUnreducedCentreSupport51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
