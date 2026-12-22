import HROriginalKMSpecHomFromCover

/-! The actual ring pushout gives a native Scheme pullback.  Test
schemes are arbitrary here: their lifts use the existing open-cover
construction of maps into Spec. No new import or axiom is needed. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeSpecPushout

open HROriginalKMSpecHomBySections HROriginalKMSpecHomFromCover
universe u

private def specCoordinateRead {W : Scheme.{u}} {Q : CommRingCat.{u}} (p : W ⟶ Spec Q) :
    Q ⟶ Γ(W, ⊤) := (Scheme.ΓSpecIso Q).inv ≫ p.appTop

private theorem specCoordinateRead_comp {W : Scheme.{u}} {Q T : CommRingCat.{u}}
    (p : W ⟶ Spec T) (k : Q ⟶ T) :
    specCoordinateRead (p ≫ Spec.map k) = k ≫ specCoordinateRead p := by
  unfold specCoordinateRead
  rw [Scheme.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

variable {R A B S : CommRingCat.{u}}
variable {f : R ⟶ A} {g : R ⟶ B} {a : A ⟶ S} {b : B ⟶ S}
variable (h : IsPushout f g a b)

private theorem specSquare (w : IsPushout f g a b) :
    Spec.map b ≫ Spec.map g = Spec.map a ≫ Spec.map f := by
  rw [← Spec.map_comp, ← Spec.map_comp, w.w]

variable (D : PullbackCone (Spec.map g) (Spec.map f))

private theorem specCone_ring_compatible :
    f ≫ specCoordinateRead D.snd = g ≫ specCoordinateRead D.fst := by
  rw [← specCoordinateRead_comp, ← specCoordinateRead_comp, D.condition]

private def specConeLiftRing : S ⟶ Γ(D.pt, ⊤) :=
  h.desc (specCoordinateRead D.snd) (specCoordinateRead D.fst) (specCone_ring_compatible D)

private def nativeSpecLift : D.pt ⟶ Spec S :=
  schemeMapToSpec D.pt (specConeLiftRing h D)

private theorem nativeSpecLift_read :
    specCoordinateRead (nativeSpecLift h D) = specConeLiftRing h D :=
  schemeMapToSpec_reads _ _

private theorem nativeSpecLift_fst : nativeSpecLift h D ≫ Spec.map b = D.fst := by
  apply affineTarget_coordinate_ext
  change specCoordinateRead (nativeSpecLift h D ≫ Spec.map b) = specCoordinateRead D.fst
  rw [specCoordinateRead_comp, nativeSpecLift_read]
  exact h.inr_desc _ _ _

private theorem nativeSpecLift_snd : nativeSpecLift h D ≫ Spec.map a = D.snd := by
  apply affineTarget_coordinate_ext
  change specCoordinateRead (nativeSpecLift h D ≫ Spec.map a) = specCoordinateRead D.snd
  rw [specCoordinateRead_comp, nativeSpecLift_read]
  exact h.inl_desc _ _ _

private theorem nativeSpecLift_unique (m : D.pt ⟶ Spec S)
    (hm₀ : m ≫ Spec.map b = D.fst) (hm₁ : m ≫ Spec.map a = D.snd) :
    m = nativeSpecLift h D := by
  apply affineTarget_coordinate_ext
  change specCoordinateRead m = specCoordinateRead (nativeSpecLift h D)
  apply h.hom_ext
  · rw [← specCoordinateRead_comp, ← specCoordinateRead_comp, hm₁, nativeSpecLift_snd]
  · rw [← specCoordinateRead_comp, ← specCoordinateRead_comp, hm₀, nativeSpecLift_fst]

include h in
theorem nativeSpec_of_ring_pushout :
    IsPullback (Spec.map b) (Spec.map a) (Spec.map g) (Spec.map f) := by
  refine ⟨⟨specSquare h⟩, ⟨?_⟩⟩
  exact PullbackCone.IsLimit.mk (specSquare h) (nativeSpecLift h) (nativeSpecLift_fst h)
    (nativeSpecLift_snd h) (nativeSpecLift_unique h)

#print axioms nativeSpec_of_ring_pushout

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeSpecPushout
