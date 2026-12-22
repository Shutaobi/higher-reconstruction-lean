import D5GeoKMAdjacent45ResidualOverlap
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
The A4/A5 ratio overlap is a genuine structure-sheaf comparison on the two
principal opens D(q4), D(p5) of those affine charts.  The arrow on the
scheme structure sheaves is proved to equal the already audited ratio map,
rather than merely defining a second ring map with the same source and target.
This is not a proof that these opens are realized inside the original X_c.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u

private theorem principal_appLE_read {R S : CommRingCat.{u}} (q : R) (f : R ⟶ S)
    (hu : (⊤ : (Spec S).Opens) ≤ Spec.map f ⁻¹ᵁ PrimeSpectrum.basicOpen q)
    (g : CommRingCat.of (Localization.Away q) ⟶ S)
    (hg : CommRingCat.ofHom (algebraMap R (Localization.Away q)) ≫ g = f) :
    (Spec.map f).appLE (PrimeSpectrum.basicOpen q) ⊤ hu ≫ (Scheme.ΓSpecIso S).hom =
      (StructureSheaf.basicOpenIso R q).hom ≫ g := by
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen q
  let r : Γ(Spec R, ⊤) ⟶ Γ(Spec R, U) :=
    (Spec R).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
  have hRes : r ≫ (Spec.map f).appLE U ⊤ hu = (Spec.map f).appTop := by
    dsimp only [r]
    rw [Scheme.Hom.map_appLE]
    exact (Scheme.Hom.app_eq_appLE (Spec.map f) (U := ⊤)).symm
  have hconst : StructureSheaf.toOpen R U = (Scheme.ΓSpecIso R).inv ≫ r :=
    Scheme.toOpen_eq R U
  have hb : CommRingCat.ofHom (algebraMap R (Localization.Away q)) ≫
      (StructureSheaf.basicOpenIso R q).inv = StructureSheaf.toOpen R U :=
    CommRingCat.hom_ext (StructureSheaf.localization_toBasicOpen R q)
  have hRead : StructureSheaf.toOpen R U ≫ (StructureSheaf.basicOpenIso R q).hom =
      CommRingCat.ofHom (algebraMap R (Localization.Away q)) := by
    rw [← hb, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (cancel_epi (StructureSheaf.toOpen R U)).mp
  calc
    _ = (Scheme.ΓSpecIso R).inv ≫
        (r ≫ (Spec.map f).appLE U ⊤ hu) ≫ (Scheme.ΓSpecIso S).hom := by
      simp only [hconst, Category.assoc]
    _ = f := by
      rw [hRes, Scheme.ΓSpecIso_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    _ = CommRingCat.ofHom (algebraMap R (Localization.Away q)) ≫ g := hg.symm
    _ = _ := by rw [← Category.assoc, hRead]

private theorem top_le_principal_of_mul_one {R : Type u} [CommRing R] (a b : R)
    (hab : a * b = 1) : (⊤ : Opens (PrimeSpectrum R)) ≤ PrimeSpectrum.basicOpen a := by
  calc
    ⊤ = PrimeSpectrum.basicOpen (1 : R) := PrimeSpectrum.basicOpen_one.symm
    _ = PrimeSpectrum.basicOpen a ⊓ PrimeSpectrum.basicOpen b := by
      rw [← PrimeSpectrum.basicOpen_mul, hab]
    _ ≤ _ := inf_le_left

variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance a45GammaFourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)
local instance a45GammaFourthSelf : Module (FourthPivot c i) (FourthPivot c i) :=
  @Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))
local instance a45GammaFourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (a45GammaFourthSelf c i).toDistribMulAction
local instance a45GammaFifthRing : CommRing (FifthPivot c i) :=
  Ideal.Quotient.commRing (fifthPivotIdeal c i)
local instance a45GammaFifthSelf : Module (FifthPivot c i) (FifthPivot c i) :=
  @Semiring.toModule (FifthPivot c i) (Ideal.Quotient.semiring (fifthPivotIdeal c i))
local instance a45GammaFifthAction : DistribMulAction (FifthPivot c i) (FifthPivot c i) :=
  (a45GammaFifthSelf c i).toDistribMulAction

private abbrev R4 : CommRingCat.{u} := CommRingCat.of (FourthPivot c i)
private abbrev R5 : CommRingCat.{u} := CommRingCat.of (FifthPivot c i)
private abbrev S5 : CommRingCat.{u} := CommRingCat.of (FifthPreviousOpen c i)

private def a45ΓRingLeft : R4 c i ⟶ S5 c i :=
  CommRingCat.ofHom ((actual_adjacent45_overlap c i).toRingHom.comp (a45Open4 c i))
private def a45ΓRingRight : R5 c i ⟶ S5 c i :=
  CommRingCat.ofHom (a45Open5 c i)

private theorem a45ΓLeftTop :
    (⊤ : (Spec (S5 c i)).Opens) ≤
      Spec.map (a45ΓRingLeft c i) ⁻¹ᵁ PrimeSpectrum.basicOpen (fourthPivotQ c i) := by
  change (⊤ : Opens (PrimeSpectrum (FifthPreviousOpen c i))) ≤
    Opens.comap (PrimeSpectrum.comap
      ((actual_adjacent45_overlap c i).toRingHom.comp (a45Open4 c i)))
      (PrimeSpectrum.basicOpen (fourthPivotQ c i))
  rw [PrimeSpectrum.comap_basicOpen]
  change (⊤ : Opens (PrimeSpectrum (FifthPreviousOpen c i))) ≤
    PrimeSpectrum.basicOpen (actual_adjacent45_overlap c i (a45Q4 c i))
  rw [(actual_adjacent45_coordinates c i).2.1]
  have h : a45P5 c i * a45Inv5 c i = 1 :=
    IsLocalization.Away.mul_invSelf (S := FifthPreviousOpen c i) (fifthPivotP c i)
  exact top_le_principal_of_mul_one (a45Inv5 c i) (a45P5 c i) ((mul_comm _ _).trans h)

private theorem a45ΓRightTop :
    (⊤ : (Spec (S5 c i)).Opens) ≤
      Spec.map (a45ΓRingRight c i) ⁻¹ᵁ PrimeSpectrum.basicOpen (fifthPivotP c i) := by
  change (⊤ : Opens (PrimeSpectrum (FifthPreviousOpen c i))) ≤
    Opens.comap (PrimeSpectrum.comap (a45Open5 c i)) (PrimeSpectrum.basicOpen (fifthPivotP c i))
  rw [PrimeSpectrum.comap_basicOpen]
  exact top_le_principal_of_mul_one (a45P5 c i) (a45Inv5 c i)
    (IsLocalization.Away.mul_invSelf (S := FifthPreviousOpen c i) (fifthPivotP c i))

def a45PullPrincipalLeft :
    Γ(Spec (R4 c i), PrimeSpectrum.basicOpen (fourthPivotQ c i)) ⟶ Γ(Spec (S5 c i), ⊤) :=
  (Spec.map (a45ΓRingLeft c i)).appLE _ ⊤ (a45ΓLeftTop c i)

def a45PullPrincipalRight :
    Γ(Spec (R5 c i), PrimeSpectrum.basicOpen (fifthPivotP c i)) ⟶ Γ(Spec (S5 c i), ⊤) :=
  (Spec.map (a45ΓRingRight c i)).appLE _ ⊤ (a45ΓRightTop c i)

theorem a45PullPrincipalLeft_read :
    a45PullPrincipalLeft c i ≫ (Scheme.ΓSpecIso (S5 c i)).hom =
      (StructureSheaf.basicOpenIso (R4 c i) (fourthPivotQ c i)).hom ≫
        (actual_adjacent45_overlap c i).toCommRingCatIso.hom :=
  principal_appLE_read (fourthPivotQ c i) (a45ΓRingLeft c i) (a45ΓLeftTop c i)
    (actual_adjacent45_overlap c i).toCommRingCatIso.hom rfl

theorem a45PullPrincipalRight_read :
    a45PullPrincipalRight c i ≫ (Scheme.ΓSpecIso (S5 c i)).hom =
      (StructureSheaf.basicOpenIso (R5 c i) (fifthPivotP c i)).hom := by
  have h := principal_appLE_read (fifthPivotP c i) (a45ΓRingRight c i) (a45ΓRightTop c i)
    (𝟙 (S5 c i)) (by rw [Category.comp_id]; rfl)
  simpa only [Category.comp_id] using h

/-- The actual A45 ratio map makes the two genuine principal-open section reads agree. -/
def a45PrincipalSectionsIso :
    Γ(Spec (R4 c i), PrimeSpectrum.basicOpen (fourthPivotQ c i)) ≅
      Γ(Spec (R5 c i), PrimeSpectrum.basicOpen (fifthPivotP c i)) :=
  StructureSheaf.basicOpenIso (R4 c i) (fourthPivotQ c i) ≪≫
    (actual_adjacent45_overlap c i).toCommRingCatIso ≪≫
    (StructureSheaf.basicOpenIso (R5 c i) (fifthPivotP c i)).symm

theorem a45PrincipalSectionsIso_readBoth :
    (a45PrincipalSectionsIso c i).hom ≫ a45PullPrincipalRight c i = a45PullPrincipalLeft c i := by
  apply (cancel_mono (Scheme.ΓSpecIso (S5 c i)).hom).mp
  rw [Category.assoc, a45PullPrincipalRight_read, a45PullPrincipalLeft_read]
  simp only [a45PrincipalSectionsIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

#print axioms a45PullPrincipalLeft_read
#print axioms a45PullPrincipalRight_read
#print axioms a45PrincipalSectionsIso_readBoth

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
