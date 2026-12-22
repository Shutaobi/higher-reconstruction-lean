import HROriginalKMQuotientReadDescent
import HROriginalKMSpecHomFromCover

/-! Compare two actual chart morphisms on a shared faithful
restriction.  The overlap must be the actual Scheme pullback and
must be cut out by the supplied surjection from the actual ring
product. No inference is made from set-theoretic density alone. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecOverlapDenseAgreement

open HROriginalKMQuotientReadDescent HROriginalKMSpecHomFromCover HROriginalKMSpecHomBySections
universe u

private def readSpec {W : Scheme.{u}} {S : CommRingCat.{u}} (p : W ⟶ Spec S) : S ⟶ Γ(W, ⊤) :=
  (Scheme.ΓSpecIso S).inv ≫ p.appTop

private theorem readSpec_on_Spec {W : Scheme.{u}} {R S : CommRingCat.{u}}
    (p : W ⟶ Spec S) (k : R ⟶ S) : readSpec (p ≫ Spec.map k) = k ≫ readSpec p := by
  unfold readSpec
  rw [Scheme.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

private theorem readSpec_on_test {W Z : Scheme.{u}} {S : CommRingCat.{u}}
    (d : Z ⟶ W) (p : W ⟶ Spec S) : readSpec (d ≫ p) = readSpec p ≫ d.appTop := by
  simp only [readSpec, Scheme.comp_appTop, Category.assoc]

theorem affineCharts_agree_of_faithful_restriction
    {R A B P C : CommRingCat.{u}} {Y W Z : Scheme.{u}}
    {f : R ⟶ A} {g : R ⟶ B} {a : A ⟶ C} {b : B ⟶ C} {aP : A ⟶ P} {bP : B ⟶ P}
    (tensorUP : IsPushout f g aP bP)
    (c : P ⟶ C) (ca : aP ≫ c = a) (cb : bP ≫ c = b) (hc : Function.Surjective c.hom)
    (j : Spec A ⟶ Y) (k : Spec B ⟶ Y)
    (targetOverlap : IsPullback (Spec.map a) (Spec.map b) j k)
    (x : W ⟶ Spec A) (y : W ⟶ Spec B) (hbase : x ≫ Spec.map f = y ≫ Spec.map g)
    (d : Z ⟶ W) (hd : Function.Injective d.appTop.hom)
    (hsmall : (d ≫ x) ≫ j = (d ≫ y) ≫ k) :
    x ≫ j = y ≫ k := by
  have hp : f ≫ readSpec x = g ≫ readSpec y := by
    rw [← readSpec_on_Spec, ← readSpec_on_Spec, hbase]
  let p := tensorUP.desc (readSpec x) (readSpec y) hp
  have pa : aP ≫ p = readSpec x := tensorUP.inl_desc _ _ _
  have pb : bP ≫ p = readSpec y := tensorUP.inr_desc _ _ _
  let z := targetOverlap.lift (d ≫ x) (d ≫ y) hsmall
  have za : z ≫ Spec.map a = d ≫ x := targetOverlap.lift_fst _ _ _
  have zb : z ≫ Spec.map b = d ≫ y := targetOverlap.lift_snd _ _ _
  have ha : a ≫ readSpec z = readSpec x ≫ d.appTop := by
    rw [← readSpec_on_Spec, za, readSpec_on_test]
  have hb : b ≫ readSpec z = readSpec y ≫ d.appTop := by
    rw [← readSpec_on_Spec, zb, readSpec_on_test]
  have comm : p ≫ d.appTop = c ≫ readSpec z := by
    apply tensorUP.hom_ext
    · rw [← Category.assoc aP p, pa, ← Category.assoc aP c, ca, ha]
    · rw [← Category.assoc bP p, pb, ← Category.assoc bP c, cb, hb]
  let φ : C ⟶ Γ(W, ⊤) := CommRingCat.ofHom
    (descendQuotientRead c.hom hc p.hom d.appTop.hom hd (readSpec z).hom
      (congrArg (fun v => v.hom) comm))
  have hφ : c ≫ φ = p :=
    CommRingCat.hom_ext (descendQuotientRead_reads c.hom hc p.hom d.appTop.hom hd (readSpec z).hom
      (congrArg (fun v => v.hom) comm))
  let m := schemeMapToSpec W φ
  have hread : readSpec m = φ := schemeMapToSpec_reads W φ
  have ma : m ≫ Spec.map a = x := by
    apply affineTarget_coordinate_ext
    change readSpec (m ≫ Spec.map a) = readSpec x
    rw [readSpec_on_Spec, hread, ← ca, Category.assoc, hφ, pa]
  have mb : m ≫ Spec.map b = y := by
    apply affineTarget_coordinate_ext
    change readSpec (m ≫ Spec.map b) = readSpec y
    rw [readSpec_on_Spec, hread, ← cb, Category.assoc, hφ, pb]
  simpa only [← Category.assoc, ma, mb] using
    congrArg (fun l : Spec C ⟶ Y => m ≫ l) targetOverlap.w

#print axioms affineCharts_agree_of_faithful_restriction

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecOverlapDenseAgreement
