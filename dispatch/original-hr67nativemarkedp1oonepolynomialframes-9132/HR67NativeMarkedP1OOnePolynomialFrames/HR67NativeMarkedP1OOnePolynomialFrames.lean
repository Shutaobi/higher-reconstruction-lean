import HigherReconstruction.HR67NativeMarkedP1OOneGlued

/-! Polynomial sections on the literal affine charts of the native O(1).
The two overlap morphisms are evaluated on these same sections: on the
left they read the old localization, on the right (before multiplying
by t) they read the old reciprocal map. These are genuine section
reads, not new chart frames or an identification of the chosen L₁. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite NativeActualRelativeSectionUnit
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u

def nativeSameFSpecPushPolynomialSection {X : Scheme.{u}} {A : CommRingCat.{u}}
    (g : Spec A ⟶ X) (W : X.Opens) (x : A) :
    chartSections W (nativeActualModuleDirectImage g (nativeStructureModule (Spec A))) :=
  (StructureSheaf.toOpen A (g ⁻¹ᵁ W)).hom x

private theorem nativeSameFSpecOpenPolynomialRead {A B : CommRingCat.{u}}
    (c : A ⟶ B) (V : (Spec A).Opens) (x : A) :
    ((Spec.map c).app V).hom ((StructureSheaf.toOpen A V).hom x) =
      (StructureSheaf.toOpen B (Spec.map c ⁻¹ᵁ V)).hom (c.hom x) := by
  let W : (Spec B).Opens := Spec.map c ⁻¹ᵁ V
  have h : StructureSheaf.toOpen A V ≫ (Spec.map c).app V =
      c ≫ StructureSheaf.toOpen B W := by
    rw [Spec.map_app]
    exact StructureSheaf.toOpen_comp_comap c.hom V
  exact congrArg (fun m : A ⟶ Γ(Spec B, W) => m.hom x) h

private theorem nativeSameFSpecPushPolynomialSection_specMap
    {X : Scheme.{u}} {A B : CommRingCat.{u}}
    (g : Spec A ⟶ X) (c : A ⟶ B) (W : X.Opens) (x : A) :
    (nativeSameFActualModuleDirectImageMap g
        (nativeActualRelativeStructureUnit (Spec.map c)).toDirectImageHom ≫
      (nativeSameFActualModuleDirectImageCompositeIso
        g (Spec.map c) (nativeStructureModule (Spec B))).inv).val.app (op W)
      (nativeSameFSpecPushPolynomialSection g W x) =
      nativeSameFSpecPushPolynomialSection (Spec.map c ≫ g) W (c.hom x) := by
  let V : (Spec A).Opens := g ⁻¹ᵁ W
  change ((Spec.map c).app V).hom ((StructureSheaf.toOpen A V).hom x) =
    (StructureSheaf.toOpen B (Spec.map c ⁻¹ᵁ V)).hom (c.hom x)
  exact nativeSameFSpecOpenPolynomialRead c V x

private theorem nativeSameFSpecPushPolynomialSection_transport
    {X : Scheme.{u}} {A : CommRingCat.{u}} {g h : Spec A ⟶ X}
    (p : g = h) (W : X.Opens) (x : A) :
    (eqToIso (congrArg (fun k : Spec A ⟶ X =>
      nativeActualModuleDirectImage k (nativeStructureModule (Spec A))) p)).hom.val.app
        (op W) (nativeSameFSpecPushPolynomialSection g W x) =
      nativeSameFSpecPushPolynomialSection h W x := by
  cases p
  rfl

variable (R : Type u) [CommRing R]

theorem nativeSameFMarkedP1OOneLeftPolynomialRead (W : (markedP1 R).Opens)
    (x : LineAffineRing R) :
    (nativeSameFMarkedP1OOneLeftOverlap R).val.app (op W)
      (nativeSameFSpecPushPolynomialSection (lineInclude R false) W x) =
      nativeSameFSpecPushPolynomialSection (nativeSameFMarkedP1OOneCommonIncl R)
        W (lineCommonRead R x) :=
  nativeSameFSpecPushPolynomialSection_specMap (lineInclude R false)
    (CommRingCat.ofHom (lineCommonRead R)) W x

theorem nativeSameFMarkedP1OOneRightPolynomialRead (W : (markedP1 R).Opens)
    (x : LineAffineRing R) :
    (nativeSameFMarkedP1OOneRightOverlapUntwisted R).val.app (op W)
      (nativeSameFSpecPushPolynomialSection (lineInclude R true) W x) =
      nativeSameFSpecPushPolynomialSection (nativeSameFMarkedP1OOneCommonIncl R)
        W (lineOtherRead R x) := by
  let g := lineInclude R true
  let h := lineRight R
  let k := nativeSameFMarkedP1OOneCommonIncl R
  let O := nativeStructureModule (lineCommon R)
  let p : h ≫ g = k := (lineOverlap_agrees R).symm
  let s := nativeSameFActualModuleDirectImageMap g
      (nativeActualRelativeStructureUnit h).toDirectImageHom ≫
    (nativeSameFActualModuleDirectImageCompositeIso g h O).inv
  let t := (eqToIso (congrArg (fun l : lineCommon R ⟶ markedP1 R =>
    nativeActualModuleDirectImage l O) p)).hom
  change t.val.app (op W) (s.val.app (op W) (nativeSameFSpecPushPolynomialSection g W x)) =
    nativeSameFSpecPushPolynomialSection k W (lineOtherRead R x)
  have hs : s.val.app (op W) (nativeSameFSpecPushPolynomialSection g W x) =
      nativeSameFSpecPushPolynomialSection (h ≫ g) W (lineOtherRead R x) :=
    nativeSameFSpecPushPolynomialSection_specMap g (CommRingCat.ofHom (lineOtherRead R)) W x
  exact (congrArg (fun z : chartSections W (nativeActualModuleDirectImage (h ≫ g) O) =>
    t.val.app (op W) z) hs).trans
      (nativeSameFSpecPushPolynomialSection_transport p W (lineOtherRead R x))

#print axioms nativeSameFSpecPushPolynomialSection
#print axioms nativeSameFMarkedP1OOneLeftPolynomialRead
#print axioms nativeSameFMarkedP1OOneRightPolynomialRead
end HigherReconstruction.D5ActualAffine
end
