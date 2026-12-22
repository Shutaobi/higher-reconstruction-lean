import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.RingTheory.Localization.Away.Basic

/-! A literal injective ring read stays injective on every selected
source principal open. The two restrictions form the original
commutative scheme square, with the exact Γ maps. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecFaithfulAway

universe u
variable {A B : CommRingCat.{u}} (g : A ⟶ B) (v : A)

def specPrincipalIncl : Spec (CommRingCat.of (Localization.Away v)) ⟶ Spec A :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away v)))

theorem specPrincipalIncl_open : IsOpenImmersion (specPrincipalIncl (A := A) v) :=
  IsOpenImmersion.of_isLocalization (S := Localization.Away v) v

theorem specPrincipalIncl_range :
    Set.range (specPrincipalIncl (A := A) v).base = (↑(PrimeSpectrum.basicOpen v) : Set (PrimeSpectrum A)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away v) v

def principalRingRead : Localization.Away v →+* Localization.Away (g v) :=
  IsLocalization.Away.map (Localization.Away v) (Localization.Away (g v)) g.hom v

private theorem principalRingRead_injective (hg : Function.Injective g.hom) :
    Function.Injective (principalRingRead g v) := by
  letI : IsLocalization ((Submonoid.powers v).map g.hom) (Localization.Away (g v)) := by
    rw [Submonoid.map_powers]
    infer_instance
  exact IsLocalization.map_injective_of_injective (Submonoid.powers v) (Localization.Away v)
    (Localization.Away (g v)) hg

def principalSpecRead : Spec (CommRingCat.of (Localization.Away (g v))) ⟶ Spec (CommRingCat.of (Localization.Away v)) :=
  Spec.map (CommRingCat.ofHom (principalRingRead g v))

theorem principalSpecRead_square :
    principalSpecRead g v ≫ specPrincipalIncl (A := A) v = specPrincipalIncl (A := B) (g v) ≫ Spec.map g := by
  rw [principalSpecRead, specPrincipalIncl, specPrincipalIncl, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun t => Spec.map t)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro k
  change principalRingRead g v (algebraMap A (Localization.Away v) k) =
    algebraMap B (Localization.Away (g v)) (g k)
  unfold principalRingRead IsLocalization.Away.map
  exact IsLocalization.map_eq _ k

theorem principalSpecRead_appTop_injective (hg : Function.Injective g.hom) :
    Function.Injective (principalSpecRead g v).appTop.hom := by
  let U := CommRingCat.of (Localization.Away v)
  let V := CommRingCat.of (Localization.Away (g v))
  let p : U ⟶ V := CommRingCat.ofHom (principalRingRead g v)
  have h := Scheme.ΓSpecIso_naturality p
  intro x y hxy
  apply (ConcreteCategory.bijective_of_isIso (C := CommRingCat) (Scheme.ΓSpecIso U).hom).1
  apply principalRingRead_injective g v hg
  have hx := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp h) x
  have hy := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp h) y
  exact hx.symm.trans ((congrArg (fun w => (Scheme.ΓSpecIso V).hom w) hxy).trans hy)

#print axioms specPrincipalIncl_range
#print axioms principalSpecRead_square
#print axioms principalSpecRead_appTop_injective

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecFaithfulAway
