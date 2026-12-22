import HigherReconstruction.HHPeriodStable
import HigherReconstruction.HHPeriodLocalFree

/-!
# Localizing the fixed finite free cover

All modules here are the actual LocalizedModule objects. We verify
localness of the localization by an elementary numerator argument and
construct the localized finite basis for the free cover.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z
namespace Support
open scoped Pointwise
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

theorem local_at (p : Ideal R) [p.IsPrime] : IsLocalRing (Localization p.primeCompl) := by
  let S := p.primeCompl
  let T := Localization S
  letI : Nontrivial T := by
    refine ⟨⟨1,0,fun h => ?_⟩⟩
    have t : algebraMap R T 1 = algebraMap R T 0 := by rw [map_one,map_zero,h]
    obtain ⟨c,hc⟩ := (IsLocalization.eq_iff_exists S T).mp t
    rw [mul_one,mul_zero] at hc
    exact (show (c:R) ∉ p from c.property) (hc.symm ▸ p.zero_mem)
  change IsLocalRing T
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  obtain ⟨⟨r,s⟩,e⟩ := IsLocalization.surj S x
  change x * algebraMap R T (s:R) = algebraMap R T r at e
  by_cases h : r ∈ p
  · right
    have h' : (s:R)-r ∉ p := by
      intro z
      exact (show (s:R) ∉ p from s.property) (by simpa using p.add_mem z h)
    have u : IsUnit (algebraMap R T ((s:R)-r)) := IsLocalization.map_units T (⟨_,h'⟩ : S)
    apply isUnit_of_mul_isUnit_left (y:=algebraMap R T (s:R))
    rw [sub_mul,one_mul,e,←map_sub]
    exact u
  · left
    exact isUnit_of_mul_isUnit_left (e.symm ▸
      (show IsUnit (algebraMap R T r) from IsLocalization.map_units T (⟨r,h⟩ : S)))

variable (S : Submonoid R)
theorem loc_comp {P N : Type u} [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]
    (a : M →ₗ[R] P) (b : P →ₗ[R] N) :
    LocalizedModule.map S (b.comp a) =
      (LocalizedModule.map S b).comp (LocalizedModule.map S a) := by
  apply LinearMap.ext
  intro z
  induction z using LocalizedModule.induction_on with
  | _ x s => rw [LocalizedModule.map_mk,LinearMap.comp_apply,LinearMap.comp_apply,
      LocalizedModule.map_mk,LocalizedModule.map_mk]

def loc_basis (n : ℕ) : Module.Basis (Fin n) (Localization S) (LocalizedModule S (Fin n → R)) :=
  (Pi.basisFun R (Fin n)).ofIsLocalizedModule (Localization S) S
    (LocalizedModule.mkLinearMap S (Fin n → R))

theorem Cover.loc_finite (c : Cover R M) : Module.Finite (Localization S) (LocalizedModule S M) := by
  letI := Module.Finite.of_basis (loc_basis S c.n)
  exact Module.Finite.of_surjective (LocalizedModule.map S c.π) (LocalizedModule.map_surjective S _ c.onto)

end Support

end HigherReconstruction.Periodic
