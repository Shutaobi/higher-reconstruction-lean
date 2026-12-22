import HigherReconstruction.HR67SameFNativeMarkedP1LeftOrigin
import HigherReconstruction.HR67SameFVdBOriginalLocalCartierEquation
import D5GeoKMOriginalRawRingPushoutWitness
import HROriginalKMNativeSpecPushout

/-! Pull the actual marked affine origin back along the original
window projection. The literal quotient by the pulled-back parameter
is the scheme pullback, not just the inverse image of the origin as a
point. No lifting or regularity of an upstairs equation is used here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecHomBySections
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeSpecPushout
open HigherReconstruction.D5Contact.HROriginalRawRingPushout
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (i : Fin (nativeSameFFiniteAffineSize X))
  (W : X.Opens) (hW : W ≤ nativeSameFFiniteAffineOpen X i)
  (e : nativeSameFOriginalReducedClosedFibreGlued f ≅ markedP1 (NativeSameFClosedResidueRing R))
  (H : Set.range (nativeSameFVdBLocalReducedLineMap f i W hW e).base ⊆
    Set.range (lineInclude (NativeSameFClosedResidueRing R) false).base)

def nativeSameFVdBLocalLeftLineCoordinateRead :
    CommRingCat.of (LineAffineRing (NativeSameFClosedResidueRing R)) ⟶
      nativeSameFVdBLocalReducedChartRing f W :=
  (Scheme.ΓSpecIso _).inv ≫ (nativeSameFVdBLocalLineProjection f i W hW e H).appTop ≫
    (Scheme.ΓSpecIso _).hom

theorem nativeSameFVdBLocalLeftLineCoordinateRead_Spec :
    Spec.map (nativeSameFVdBLocalLeftLineCoordinateRead f i W hW e H) =
      nativeSameFVdBLocalLineProjection f i W hW e H := by
  apply affineTarget_coordinate_ext
  rw [← Scheme.ΓSpecIso_inv_naturality]
  simp only [nativeSameFVdBLocalLeftLineCoordinateRead, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem nativeSameFVdBLocalLeftLineCoordinateRead_X :
    (nativeSameFVdBLocalLeftLineCoordinateRead f i W hW e H).hom
        (lineX (NativeSameFClosedResidueRing R)) =
      nativeSameFVdBLocalReducedParameter f i W hW e H := rfl

abbrev nativeSameFVdBLocalLeftLineOriginIdeal :
    Ideal (NativeSameFReducedClosedFibreChartRing f W) :=
  Ideal.span {nativeSameFVdBLocalReducedParameter f i W hW e H}

def nativeSameFVdBLocalLeftLineOriginResidueRead :
    NativeSameFClosedResidueRing R →+*
      (NativeSameFReducedClosedFibreChartRing f W ⧸
        nativeSameFVdBLocalLeftLineOriginIdeal f i W hW e H) :=
  ((Ideal.Quotient.mk (nativeSameFVdBLocalLeftLineOriginIdeal f i W hW e H)).comp
    (nativeSameFVdBLocalLeftLineCoordinateRead f i W hW e H).hom).comp MvPolynomial.C

def nativeSameFVdBLocalLeftLineOriginPushout :
    OriginalRawPushoutWitness
      (nativeSameFMarkedP1LeftOriginEval (NativeSameFClosedResidueRing R))
      (nativeSameFVdBLocalLeftLineCoordinateRead f i W hW e H).hom
      (nativeSameFVdBLocalLeftLineOriginResidueRead f i W hW e H)
      (Ideal.Quotient.mk (nativeSameFVdBLocalLeftLineOriginIdeal f i W hW e H)) := by
  let κ := NativeSameFClosedResidueRing R
  let A := LineAffineRing κ
  let B := NativeSameFReducedClosedFibreChartRing f W
  let x : A := lineX κ
  let ev : A →+* κ := nativeSameFMarkedP1LeftOriginEval κ
  let p : A →+* B := (nativeSameFVdBLocalLeftLineCoordinateRead f i W hW e H).hom
  let t : B := nativeSameFVdBLocalReducedParameter f i W hW e H
  let J : Ideal B := nativeSameFVdBLocalLeftLineOriginIdeal f i W hW e H
  let q := Ideal.Quotient.mk J
  let r := nativeSameFVdBLocalLeftLineOriginResidueRead f i W hW e H
  have hx : p x = t := nativeSameFVdBLocalLeftLineCoordinateRead_X f i W hW e H
  have ht : q t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have hx0 : (q.comp p) x = 0 := (congrArg (fun z : B => q z) hx).trans ht
  have hker : RingHom.ker ev ≤ RingHom.ker (q.comp p) := by
    change RingHom.ker (nativeSameFMarkedP1LeftOriginEval κ) ≤ _
    rw [nativeSameFMarkedP1LeftOriginEval_ker]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hx0))
  let desc (T : Type u) [CommRing T] (v : κ →+* T) (w : B →+* T)
      (h : v.comp ev = w.comp p) : (B ⧸ J) →+* T := by
    have hX : w t = 0 := by
      calc
        w t = w (p x) := congrArg (fun z : B => w z) hx.symm
        _ = v (ev x) := (DFunLike.congr_fun h x).symm
        _ = 0 := (congrArg (fun z : κ => v z)
          (nativeSameFMarkedP1LeftOriginEval_X κ)).trans (map_zero v)
    have hJ : J ≤ RingHom.ker w := Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hX))
    exact Ideal.Quotient.lift J w (fun z hz => RingHom.mem_ker.mp (hJ hz))
  change OriginalRawPushoutWitness ev p r q
  refine
    { square := ?_
      desc := desc
      desc_left := ?_
      desc_right := by
        intro T _ v w h
        exact RingHom.ext fun _ => rfl
      desc_unique := ?_ }
  · apply RingHom.ext
    intro y
    have hdiff : y - MvPolynomial.C (ev y) ∈ RingHom.ker ev := by
      apply RingHom.mem_ker.mpr
      rw [map_sub]
      have hi : ev (MvPolynomial.C (ev y)) = ev y := nativeSameFMarkedP1LeftOriginEval_C κ _
      rw [hi, sub_self]
    have hz := RingHom.mem_ker.mp (hker hdiff)
    rw [map_sub] at hz
    exact (sub_eq_zero.mp hz).symm
  · intro T _ v w h
    apply RingHom.ext
    intro y
    change w (p (MvPolynomial.C y)) = v y
    exact (DFunLike.congr_fun h (MvPolynomial.C y)).symm.trans
      (congrArg (fun z : κ => v z) (nativeSameFMarkedP1LeftOriginEval_C κ y))
  · intro T _ v w h g _ hg
    apply RingHom.ext
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact DFunLike.congr_fun hg z

theorem nativeSameFVdBLocalLeftLineOrigin_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (nativeSameFVdBLocalLeftLineOriginIdeal f i W hW e H))))
      (Spec.map (CommRingCat.ofHom (nativeSameFVdBLocalLeftLineOriginResidueRead f i W hW e H)))
      (nativeSameFVdBLocalLineProjection f i W hW e H)
      (nativeSameFMarkedP1LeftOriginAffineMap (NativeSameFClosedResidueRing R)) := by
  rw [← nativeSameFVdBLocalLeftLineCoordinateRead_Spec f i W hW e H]
  change IsPullback _ _ (Spec.map (CommRingCat.ofHom
    (nativeSameFVdBLocalLeftLineCoordinateRead f i W hW e H).hom)) _
  exact nativeSpec_of_ring_pushout (nativeSameFVdBLocalLeftLineOriginPushout f i W hW e H).isPushout

#print axioms nativeSameFVdBLocalLeftLineCoordinateRead_Spec
#print axioms nativeSameFVdBLocalLeftLineCoordinateRead_X
#print axioms nativeSameFVdBLocalLeftLineOriginPushout
#print axioms nativeSameFVdBLocalLeftLineOrigin_isPullback
end HigherReconstruction.D5ActualAffine
end
