import D5GeoKMAdjacent45ResidualOverlap
import D5NativePrincipalAppLERead

/-! A45 true principal-open restrictions. Each localization and arrow is bundled once. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u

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
private abbrev Q4 : R4 c i := fourthPivotQ c i
private abbrev P5 : R5 c i := fifthPivotP c i
private abbrev S4 : CommRingCat.{u} := CommRingCat.of (Localization.Away (Q4 c i))
private abbrev S5 : CommRingCat.{u} := CommRingCat.of (Localization.Away (P5 c i))

private def a45PrincipalRingIso : S4 c i ≅ S5 c i :=
  (actual_adjacent45_overlap c i).toCommRingCatIso

private def a45ΓLoc4 : R4 c i ⟶ S4 c i :=
  CommRingCat.ofHom (algebraMap (R4 c i) (Localization.Away (Q4 c i)))
private def a45ΓRingRight : R5 c i ⟶ S5 c i :=
  CommRingCat.ofHom (algebraMap (R5 c i) (Localization.Away (P5 c i)))
private def a45ΓRingLeft : R4 c i ⟶ S5 c i :=
  a45ΓLoc4 c i ≫ (a45PrincipalRingIso c i).hom

private theorem a45ΓLeftTop :
    (⊤ : (Spec (S5 c i)).Opens) ≤
      Spec.map (a45ΓRingLeft c i) ⁻¹ᵁ PrimeSpectrum.basicOpen (Q4 c i) := by
  change (⊤ : Opens (PrimeSpectrum (FifthPreviousOpen c i))) ≤
    Opens.comap (PrimeSpectrum.comap
      ((actual_adjacent45_overlap c i).toRingHom.comp (a45Open4 c i)))
      (PrimeSpectrum.basicOpen (Q4 c i))
  rw [PrimeSpectrum.comap_basicOpen]
  change (⊤ : Opens (PrimeSpectrum (FifthPreviousOpen c i))) ≤
    PrimeSpectrum.basicOpen (actual_adjacent45_overlap c i (a45Q4 c i))
  rw [(actual_adjacent45_coordinates c i).2.1]
  have h : a45P5 c i * a45Inv5 c i = 1 :=
    IsLocalization.Away.mul_invSelf (S := FifthPreviousOpen c i) (fifthPivotP c i)
  exact top_le_principal_of_mul_one (a45Inv5 c i) (a45P5 c i) ((mul_comm _ _).trans h)

private theorem a45ΓRightTop :
    (⊤ : (Spec (S5 c i)).Opens) ≤
      Spec.map (a45ΓRingRight c i) ⁻¹ᵁ PrimeSpectrum.basicOpen (P5 c i) := by
  change (⊤ : Opens (PrimeSpectrum (FifthPreviousOpen c i))) ≤
    Opens.comap (PrimeSpectrum.comap (a45Open5 c i)) (PrimeSpectrum.basicOpen (P5 c i))
  rw [PrimeSpectrum.comap_basicOpen]
  exact top_le_principal_of_mul_one (a45P5 c i) (a45Inv5 c i)
    (IsLocalization.Away.mul_invSelf (S := FifthPreviousOpen c i) (fifthPivotP c i))

def a45PullPrincipalLeft :
    Γ(Spec (R4 c i), PrimeSpectrum.basicOpen (Q4 c i)) ⟶ Γ(Spec (S5 c i), ⊤) :=
  (Spec.map (a45ΓRingLeft c i)).appLE _ ⊤ (a45ΓLeftTop c i)

def a45PullPrincipalRight :
    Γ(Spec (R5 c i), PrimeSpectrum.basicOpen (P5 c i)) ⟶ Γ(Spec (S5 c i), ⊤) :=
  (Spec.map (a45ΓRingRight c i)).appLE _ ⊤ (a45ΓRightTop c i)

theorem a45PullPrincipalLeft_read :
    a45PullPrincipalLeft c i ≫ (Scheme.ΓSpecIso (S5 c i)).hom =
      (StructureSheaf.basicOpenIso (R4 c i) (Q4 c i)).hom ≫ (a45PrincipalRingIso c i).hom := by
  change (Spec.map (a45ΓRingLeft c i)).appLE (PrimeSpectrum.basicOpen (Q4 c i)) ⊤
    (a45ΓLeftTop c i) ≫ (Scheme.ΓSpecIso (S5 c i)).hom = _
  exact w4PrincipalAppLE_read (R := R4 c i) (S := S5 c i) (Q4 c i)
    (a45ΓRingLeft c i) (a45ΓLeftTop c i) (a45PrincipalRingIso c i).hom rfl

theorem a45PullPrincipalRight_read :
    a45PullPrincipalRight c i ≫ (Scheme.ΓSpecIso (S5 c i)).hom =
      (StructureSheaf.basicOpenIso (R5 c i) (P5 c i)).hom := by
  have hFac : CommRingCat.ofHom (algebraMap (R5 c i) (Localization.Away (P5 c i))) ≫
      𝟙 (S5 c i) = a45ΓRingRight c i := Category.comp_id (a45ΓRingRight c i)
  have h := w4PrincipalAppLE_read (R := R5 c i) (S := S5 c i) (P5 c i)
    (a45ΓRingRight c i) (a45ΓRightTop c i) (𝟙 (S5 c i)) hFac
  simpa only [Category.comp_id] using h

/-- The actual A45 ratio map makes the two genuine principal-open section reads agree. -/
def a45PrincipalSectionsIso :
    Γ(Spec (R4 c i), PrimeSpectrum.basicOpen (Q4 c i)) ≅
      Γ(Spec (R5 c i), PrimeSpectrum.basicOpen (P5 c i)) :=
  StructureSheaf.basicOpenIso (R4 c i) (Q4 c i) ≪≫
    a45PrincipalRingIso c i ≪≫ (StructureSheaf.basicOpenIso (R5 c i) (P5 c i)).symm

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
