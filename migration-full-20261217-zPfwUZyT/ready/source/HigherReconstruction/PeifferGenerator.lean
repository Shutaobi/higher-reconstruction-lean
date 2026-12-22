import HigherReconstruction.PeifferSingularSupport
import Mathlib.LinearAlgebra.Basis.Prod

/-! # Local freeness of T⊕M from local freeness of M

The geometric hypothesis in §5.2 is stated on M alone. This computes
the actual module localization of the chosen generator, by a direct
product argument with one common denominator.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {T M : Type u} [CommRing T] [AddCommGroup M] [Module T M]

variable (S : Submonoid T) (D : Type u) [CommRing D] [Algebra T D] [IsLocalization S D]
  {N : Type u} [AddCommGroup N] [Module T N] [Module D N] [IsScalarTower T D N]
  (f : M →ₗ[T] N) [IsLocalizedModule S f]

theorem direct_localized :
    IsLocalizedModule S ((Algebra.linearMap T D).prodMap f) where
  map_units c := by
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (fun x : D × N => (c:T) • x)
    simp_rw [← IsScalarTower.algebraMap_smul D (c:T)]
    exact (IsLocalization.map_units D c).smul_bijective
  surj := by
    rintro ⟨x,y⟩
    obtain ⟨⟨a,s⟩,hx⟩ := IsLocalizedModule.surj S (Algebra.linearMap T D) x
    obtain ⟨⟨b,t⟩,hy⟩ := IsLocalizedModule.surj S f y
    change (s:T) • x = (Algebra.linearMap T D) a at hx
    change (t:T) • y = f b at hy
    refine ⟨⟨((t:T)*a,(s:T) • b),s*t⟩,?_⟩
    apply Prod.ext
    · change ((s:T)*(t:T)) • x = (Algebra.linearMap T D) ((t:T)*a)
      rw [mul_comm (s:T),mul_smul,hx,← map_smul]
      rfl
    · change ((s:T)*(t:T)) • y = f ((s:T) • b)
      rw [mul_smul,hy,map_smul]
  exists_of_eq := by
    rintro ⟨a,b⟩ ⟨x,y⟩ h
    obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_iff_exists S (Algebra.linearMap T D)).mp
      (show (Algebra.linearMap T D) a = (Algebra.linearMap T D) x from congrArg Prod.fst h)
    obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_iff_exists S f).mp
      (show f b = f y from congrArg Prod.snd h)
    change (s:T) • a = (s:T) • x at hs
    change (t:T) • b = (t:T) • y at ht
    refine ⟨s*t,Prod.ext ?_ ?_⟩
    · change ((s:T)*(t:T)) • a = ((s:T)*(t:T)) • x
      rw [mul_comm (s:T),mul_smul,mul_smul,hs]
    · change ((s:T)*(t:T)) • b = ((s:T)*(t:T)) • y
      rw [mul_smul,mul_smul,ht]

variable (M)
def directEquiv : LocalizedModule S (T × M) ≃ₗ[Localization S]
    (Localization S × LocalizedModule S M) :=
  let f := LocalizedModule.mkLinearMap S M
  let g := (Algebra.linearMap T (Localization S)).prodMap f
  letI : IsLocalizedModule S g := direct_localized S (Localization S) f
  (IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S (T × M)) g).extendScalarsOfIsLocalization
    S (Localization S)

variable {M}
def Locus.generator (B : Locus T M) : Locus T (T × M) where
  singular := B.singular
  dim := B.dim
  regular := by
    intro P hp not
    haveI := B.regular P not
    exact Module.Free.of_equiv (directEquiv M P.primeCompl).symm

#print axioms directEquiv
#print axioms Locus.generator
end HigherReconstruction.FiniteQuotient

