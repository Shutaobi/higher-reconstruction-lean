import HigherReconstruction.HHPeriodLocalize

/-!
# §§2,4: the actual support of the stable endomorphism module

We clear a denominator in localized Hom using finite presentation and
then a second denominator to turn equality after localization into
equality upstairs. Conversely, a splitting up to a scalar outside the
prime gives a localized splitting. This is a free-locus test, not a
hypothesis identifying an unspecified support with nonfreeness.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z
namespace Support
open scoped Pointwise
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

namespace Cover
variable (c : Cover R M) (S : Submonoid R)

theorem loc_projective (r : S) (i : M →ₗ[R] (Fin c.n → R))
    (e : c.π.comp i = (r:R) • LinearMap.id) :
    Module.Projective (Localization S) (LocalizedModule S M) := by
  letI := Module.Free.of_basis (loc_basis S c.n)
  have t : (LocalizedModule.map S c.π).comp (LocalizedModule.map S i) =
      (r:R) • LinearMap.id := by rw [← loc_comp,e,map_smul,LocalizedModule.map_id]
  obtain ⟨w,hw⟩ := (IsLocalization.map_units (Localization S) r).exists_left_inv
  refine Module.Projective.of_split (w • LocalizedModule.map S i) (LocalizedModule.map S c.π) ?_
  apply LinearMap.ext
  intro x
  have s : LocalizedModule.map S c.π (LocalizedModule.map S i x) = (r:R) • x :=
    LinearMap.congr_fun t x
  rw [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,s,LinearMap.id_apply]
  rw [← IsScalarTower.algebraMap_smul (Localization S) (r:R) x,smul_smul,hw,one_smul]

theorem clear [IsNoetherianRing R] [Module.Finite R M]
    [Module.Projective (Localization S) (LocalizedModule S M)] :
    ∃ (r : S) (i : M →ₗ[R] (Fin c.n → R)), c.π.comp i = (r:R) • LinearMap.id := by
  letI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  obtain ⟨j,hj⟩ := Module.projective_lifting_property (LocalizedModule.map S c.π)
    LinearMap.id (LocalizedModule.map_surjective S c.π c.onto)
  obtain ⟨⟨i,r⟩,e⟩ := IsLocalizedModule.surj S
    (LocalizedModule.map S (M:=M) (N:=Fin c.n → R)) j
  change (r:R) • j = LocalizedModule.map S i at e
  have t : LocalizedModule.map S (c.π.comp i) =
      LocalizedModule.map S ((r:R) • (LinearMap.id : M →ₗ[R] M)) := by
    rw [loc_comp,← e,map_smul,LocalizedModule.map_id]
    apply LinearMap.ext
    intro x
    have z : LocalizedModule.map S c.π (j x) = x := LinearMap.congr_fun hj x
    rw [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.id_apply]
    rw [← IsScalarTower.algebraMap_smul (Localization S) (r:R) (j x),map_smul,z,
      IsScalarTower.algebraMap_smul]
  obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_iff_exists S
    (LocalizedModule.map S (M:=M) (N:=M))).mp t
  refine ⟨s*r,(s:R) • i,?_⟩
  rw [LinearMap.comp_smul,Submonoid.coe_mul,mul_smul]
  exact hs

theorem away_iff_free [IsNoetherianRing R] [Module.Finite R M]
    (p : Ideal R) [hp : p.IsPrime] :
    p ∉ locus R c.stable ↔
      Module.Free (Localization p.primeCompl) (LocalizedModule p.primeCompl M) := by
  rw [c.away_iff p hp]
  constructor
  · rintro ⟨r,hr,i,e⟩
    letI := local_at p
    letI := c.loc_finite p.primeCompl
    letI := c.loc_projective p.primeCompl ⟨r,hr⟩ i e
    exact local_free
  · intro h
    obtain ⟨r,i,e⟩ := c.clear p.primeCompl
    exact ⟨r.val,r.property,i,e⟩

end Cover

def nonfree (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] : Set (Ideal R) :=
  {p | ∃ hp : p.IsPrime,
    ¬Module.Free (Localization (@Ideal.primeCompl R _ p hp))
      (LocalizedModule (@Ideal.primeCompl R _ p hp) M)}

theorem stable_locus [IsNoetherianRing R] [Module.Finite R M] (c : Cover R M) :
    locus R c.stable = nonfree R M := by
  classical
  ext p
  constructor
  · intro h
    letI := h.1
    exact ⟨h.1,fun t => ((c.away_iff_free p).mpr t) h⟩
  · rintro ⟨hp,h⟩
    letI := hp
    by_contra z
    exact h ((c.away_iff_free p).mp z)

end Support

end HigherReconstruction.Periodic
