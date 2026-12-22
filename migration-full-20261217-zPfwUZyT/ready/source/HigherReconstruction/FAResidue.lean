import HigherReconstruction.FASequence

/-!
# The local residue field is the localization of the global prime quotient
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {R M N F G X : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G] [AddCommGroup X] [Module R X]


variable (P : Ideal R) [P.IsPrime]

abbrev loc := Localization P.primeCompl
abbrev val := LocalizedModule P.primeCompl (R ⧸ P)

def reduce : loc P →ₗ[loc P] val P :=
  IsLocalizedModule.mapExtendScalars P.primeCompl (Algebra.linearMap R (loc P))
    (LocalizedModule.mkLinearMap P.primeCompl (R ⧸ P)) (loc P) P.mkQ

theorem reduce_apply (x : R) :
    reduce P (algebraMap R (loc P) x) = LocalizedModule.mk (P.mkQ x) 1 :=
  IsLocalizedModule.map_apply P.primeCompl (Algebra.linearMap R (loc P))
    (LocalizedModule.mkLinearMap P.primeCompl (R ⧸ P)) P.mkQ x

theorem reduce_onto : Function.Surjective (reduce P) := by
  intro y
  obtain ⟨⟨v,t⟩,e⟩ := IsLocalizedModule.surj P.primeCompl
    (LocalizedModule.mkLinearMap P.primeCompl (R ⧸ P)) y
  obtain ⟨x,rfl⟩ := P.mkQ_surjective v
  obtain ⟨b,hb⟩ := (IsLocalization.map_units (loc P) t).exists_left_inv
  have H : algebraMap R (loc P) (t:R) • y = LocalizedModule.mk (P.mkQ x) 1 := by
    rw [IsScalarTower.algebraMap_smul]
    exact e
  exact ⟨b • algebraMap R (loc P) x,by rw [map_smul,reduce_apply,←H,←mul_smul,hb,one_smul]⟩

theorem reduce_one : reduce P 1 ≠ 0 := by
  intro h
  rw [←map_one (algebraMap R (loc P)),reduce_apply,←LocalizedModule.zero_mk (1:P.primeCompl),
    LocalizedModule.mk_eq] at h
  obtain ⟨t,ht⟩ := h
  rw [one_smul,smul_zero,smul_zero] at ht
  have hx : P.mkQ (t:R) = 0 := by
    change (t:R) • P.mkQ 1 = 0 at ht
    rwa [←map_smul,smul_eq_mul,mul_one] at ht
  exact t.property ((Submodule.Quotient.mk_eq_zero P).mp hx)

variable [IsLocalRing (loc P)]

theorem reduce_ker : LinearMap.ker (reduce P) = maximalIdeal (loc P) := by
  apply Submodule.ext
  intro y
  constructor
  · intro hy
    change ¬ IsUnit y
    intro hu
    obtain ⟨b,hb⟩ := hu.exists_left_inv
    apply reduce_one P
    rw [←hb,←smul_eq_mul,map_smul,show reduce P y = 0 from hy,smul_zero]
  · intro hy
    obtain ⟨⟨a,s⟩,e⟩ := IsLocalizedModule.surj P.primeCompl (Algebra.linearMap R (loc P)) y
    have H : algebraMap R (loc P) (s:R) * y = algebraMap R (loc P) a := by
      rw [←Algebra.smul_def]
      exact e
    have ha : a ∈ P := by
      by_contra h
      apply (show ¬ IsUnit y from hy)
      apply isUnit_of_mul_isUnit_right (x := algebraMap R (loc P) (s:R))
      rw [H]
      exact IsLocalization.map_units (loc P) (⟨a,h⟩ : P.primeCompl)
    change reduce P y = 0
    apply (IsLocalization.map_units (loc P) s).smul_bijective.1
    change algebraMap R (loc P) (s:R) • reduce P y = algebraMap R (loc P) (s:R) • 0
    rw [←map_smul,smul_eq_mul,H,reduce_apply,
      show P.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero P).mpr ha,
      LocalizedModule.zero_mk,smul_zero]

def residueEquiv : ((loc P) ⧸ maximalIdeal (loc P)) ≃ₗ[loc P] val P := by
  rw [← reduce_ker P]
  exact (reduce P).quotKerEquivOfSurjective (reduce_onto P)

#print axioms reduce_ker
#print axioms residueEquiv
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

