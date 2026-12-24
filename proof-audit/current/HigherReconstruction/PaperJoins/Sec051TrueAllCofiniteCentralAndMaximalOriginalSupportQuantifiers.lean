import HigherReconstruction.PaperJoins.Sec051OriginalCentreScalarSupportAndSandwich

/- The two paper §5.1 support quantifiers, before choosing any geometric
parameter: central elements of rad A lie in the centre's Jacobson radical;
any cofinite such element has the same radical. Also rad(mZ)=J follows
from the actual chosen t, not from faithfulness of a false reduced centre. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
  D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
variable (R A : Type u) [CommRing R] [Ring A] [Algebra R A]

theorem centralInJacobsonOfRing51 (g : Subalgebra.center R A)
    (hg : (g : A) ∈ (⊥ : Ideal A).jacobson) :
    g ∈ (⊥ : Ideal (Subalgebra.center R A)).jacobson := by
  apply Ideal.mem_jacobson_iff.mpr
  intro y
  obtain ⟨z,hz⟩ := Ideal.mem_jacobson_iff.mp hg (y:A)
  let a : Subalgebra.center R A := y*g+1
  have hzL : z * (a:A) = 1 := by
    change z * ((y:A)*(g:A)+1) = 1
    have eq := sub_eq_zero.mp (Ideal.mem_bot.mp hz)
    simpa only [mul_add,mul_assoc,mul_one] using eq
  have ha (x : A) : x * (a:A) = (a:A) * x :=
    (Subalgebra.mem_center_iff.mp a.property) x
  have hzR : (a:A)*z=1 := (ha z).symm.trans hzL
  have hzc : z ∈ Subalgebra.center R A := Subalgebra.mem_center_iff.mpr fun x => by
    calc
      _ = (z * (a:A)) * x * z := by rw [hzL,one_mul]
      _ = z * ((a:A) * x) * z := by rw [mul_assoc z (a:A) x]
      _ = z * (x * (a:A)) * z := congrArg (fun q : A => z*q*z) (ha x).symm
      _ = (z*x) * ((a:A)*z) := by simp only [mul_assoc]
      _ = z*x := by rw [hzR,mul_one]
  refine ⟨⟨z,hzc⟩,Ideal.mem_bot.mpr ?_⟩
  apply Subtype.ext
  change z*(y:A)*(g:A)+z-1=0
  exact Ideal.mem_bot.mp hz

attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
variable (K : Type u) [Field K] [Algebra K R] [Algebra K A] [IsScalarTower K R A]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R A]

omit [IsLocalRing R] in
theorem arbitraryCofiniteCentralRadical51 (g : Subalgebra.center R A)
    (hg : (g:A) ∈ (⊥ : Ideal A).jacobson)
    (closed : Module.Finite K (A ⧸ LinearMap.range (LinearMap.mulLeft K (g:A)))) :
    (Ideal.span ({g} : Set (Subalgebra.center R A))).radical =
      (⊥ : Ideal (Subalgebra.center R A)).jacobson := by
  let Z := Subalgebra.center R A
  letI : Algebra K Z := ((algebraMap R Z).comp (algebraMap K R)).toAlgebra
  letI : IsScalarTower K Z A := IsScalarTower.of_algebraMap_eq (fun x => by
    change algebraMap K A x = algebraMap R A (algebraMap K R x)
    exact IsScalarTower.algebraMap_apply K R A x)
  letI : Module.Finite R Z := originalCentreFiniteOverBase51 R A
  letI : IsNoetherianRing Z := IsNoetherianRing.of_finite R Z
  letI : Module.Finite Z A := Module.Finite.of_restrictScalars_finite R Z A
  have same : Series.fibre K A g = LinearMap.range (LinearMap.mulLeft K (g:A)) := by
    ext x
    change (∃ y : A, g • y = x) ↔ ∃ y : A, (g:A) * y = x
    rfl
  have closedZ : Module.Finite K (A ⧸ Series.fibre K A g) := by
    rw [same]
    exact closed
  exact finiteFibreJacRadical51 K Z A (fun _ _ eq => Subtype.ext eq) g
    (centralInJacobsonOfRing51 R A g hg) closedZ

-- rad(mZ) is exactly J; use the real t-support equality for the reverse
-- inclusion and finite-centre residue annihilation for mZ⊆J.
omit [Field K] [Algebra K R] [Algebra K A] [IsScalarTower K R A] in
theorem originalCentreMaximalSupportRadical51 (t : R) (ht : t ∈ maximalIdeal R)
    (support : (centrePrincipal51 R A t).radical = centreJac51 R A) :
    (Ideal.map (algebraMap R (Subalgebra.center R A)) (maximalIdeal R)).radical =
      centreJac51 R A := by
  let Z := Subalgebra.center R A
  letI : Module.Finite R Z := originalCentreFiniteOverBase51 R A
  have hm : Ideal.map (algebraMap R Z) (maximalIdeal R) ≤ (⊥ : Ideal Z).jacobson :=
    Ideal.map_le_iff_le_comap.mpr fun x hx => by
      apply Ideal.mem_sInf.mpr
      intro I hI
      have hh := SemiLocal.residue_kills R Z (⟨I,hI.2⟩ : MaximalSpectrum Z) hx (1:Z)
      simpa only [Algebra.smul_def,mul_one] using hh
  have ht0 : Ideal.span {algebraMap R Z t} ≤ Ideal.map (algebraMap R Z) (maximalIdeal R) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ ht)
  apply le_antisymm
  · exact (Ideal.isRadical_jacobson _).radical_le_iff.mpr hm
  · have hmono : (centrePrincipal51 R A t).radical ≤
        (Ideal.map (algebraMap R Z) (maximalIdeal R)).radical := Ideal.radical_mono ht0
    rw [support] at hmono
    exact hmono

#print axioms centralInJacobsonOfRing51
#print axioms arbitraryCofiniteCentralRadical51
#print axioms originalCentreMaximalSupportRadical51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
