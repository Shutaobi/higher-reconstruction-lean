import HigherReconstruction.HR67NativeMarkedP1OOneOverlapTransition
import HROriginalKMMarkedP1StandardBaseMap
import D5NativeKMBasePrincipalRingFace

/-! Pulling the actual marked common open along its scalar map
preserves both degree-one transition coefficients on the actual
sections. This does not assert a base-change iso of module sheaves. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
universe u
variable {R B : Type u} [CommRing R] [CommRing B]

private theorem actualMarkedP1CommonSectionScalar_baseChange (s : R →+* B)
    (W : (lineCommon R).Opens) (x : LineCommonRing R) :
    ((lineStdCommonMap s).app W).hom
        (nativeActualOpenBaseScalar (Scheme.ΓSpecIso (CommRingCat.of (LineCommonRing R))).inv.hom W x) =
      nativeActualOpenBaseScalar (Scheme.ΓSpecIso (CommRingCat.of (LineCommonRing B))).inv.hom
        (lineStdCommonMap s ⁻¹ᵁ W) (lineCommonBaseMap s x) := by
  let g := lineStdCommonMap s
  let V := g ⁻¹ᵁ W
  let A := CommRingCat.of (LineCommonRing R)
  let D := CommRingCat.of (LineCommonRing B)
  let a : A ⟶ D := CommRingCat.ofHom (lineCommonBaseMap s)
  let r₀ := (lineCommon R).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op
  let r₁ := (lineCommon B).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
  have hf : r₀ ≫ g.app W = g.appTop ≫ r₁ := by
    have h := appTop_principalFace_square g W V le_rfl
    have e : g.appLE W V le_rfl = g.app W := Scheme.Hom.appLE_eq_app g
    rw [e] at h
    exact h
  have ht : (Scheme.ΓSpecIso A).inv ≫ g.appTop = a ≫ (Scheme.ΓSpecIso D).inv :=
    (Scheme.ΓSpecIso_inv_naturality a).symm
  change (g.app W).hom (r₀.hom ((Scheme.ΓSpecIso A).inv.hom x)) =
    r₁.hom ((Scheme.ΓSpecIso D).inv.hom (a.hom x))
  calc
    _ = r₁.hom (g.appTop.hom ((Scheme.ΓSpecIso A).inv.hom x)) :=
      congrArg (fun k : (lineCommon R).presheaf.obj (op (⊤ : (lineCommon R).Opens)) ⟶
        (lineCommon B).presheaf.obj (op V) => k.hom ((Scheme.ΓSpecIso A).inv.hom x)) hf
    _ = _ := congrArg r₁.hom
      (congrArg (fun k : A ⟶ (lineCommon B).presheaf.obj (op (⊤ : (lineCommon B).Opens)) =>
        k.hom x) ht)

theorem actualMarkedP1OOneOverlapTransition_baseChange (s : R →+* B) (W : (lineCommon R).Opens) :
    let V := lineStdCommonMap s ⁻¹ᵁ W
    ((lineStdCommonMap s).app W).hom (nativeSameFMarkedP1OOneOverlapTransition R W).val =
      (nativeSameFMarkedP1OOneOverlapTransition B V).val ∧
    ((lineStdCommonMap s).app W).hom (nativeSameFMarkedP1OOneOverlapTransition R W).inv =
      (nativeSameFMarkedP1OOneOverlapTransition B V).inv := by
  let V := lineStdCommonMap s ⁻¹ᵁ W
  let read := nativeActualOpenBaseScalar
    (Scheme.ΓSpecIso (CommRingCat.of (LineCommonRing B))).inv.hom V
  have hx : lineCommonBaseMap s (lineCommonRead R (lineX R)) = lineCommonRead B (lineX B) :=
    (DFunLike.congr_fun (lineCommonBaseMap_left s) (lineX R)).trans
      (congrArg (lineCommonRead B) (lineAffineBaseMap_x s))
  constructor
  · exact (actualMarkedP1CommonSectionScalar_baseChange s W (lineCommonRead R (lineX R))).trans
      (congrArg read hx)
  · exact (actualMarkedP1CommonSectionScalar_baseChange s W (lineCommonInv R)).trans
      (congrArg read (lineCommonBaseMap_inv s))

#print axioms actualMarkedP1OOneOverlapTransition_baseChange
end HigherReconstruction.D5ActualAffine
end
