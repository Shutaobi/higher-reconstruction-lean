import D5GeoKMW4ActualDenseKernel
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
The native scheme cut of the Katz–Morrison fourth ratio chart.

Work over the *universal* marked Cartan base. The ambient coordinate ring
belongs to the genuine projective open v,u₁,u₂,u₃,v₄ ≠ 0, with literal old
coordinates ξ₁,ξ₂,ξ₃,η₄; the dense graph reading uses the actual y′/ℓ₅
fractions. The affine image comparison below only uses the established
two-sided affine kernel computation, not equality on closed points.

The subsequent open immersion has a precise integration boundary:
j realizes this very ambient projective open, and the given pullback square
says that the actual universal projective graph morphism on its dense
domain restricts to the already constructed Spec(γ₄). Its target is the
scheme-theoretic image of that actual morphism, not a glued replacement.
Obtain the paper's completed chart by two base changes of this resulting
open immersion; never commute formation of this image with completion.

Build prerequisite: exact Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
and transitive imports from the pinned mathlib revision. Source-only; that
dependency closure is not certified by the affine ring receipts.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
variable (K : Type u) [Field K]

local instance nativeW4OldRing : CommRing (OldVChart K) :=
  Ideal.Quotient.commRing (oldVChartIdeal K)
local instance nativeW4OldModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance nativeW4OldAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (nativeW4OldModule K).toDistribMulAction

abbrev w4AmbientSpec : Scheme.{u} := Spec (CommRingCat.of (B4 K))
abbrev w4PivotSpec : Scheme.{u} := Spec (CommRingCat.of (E4 K))
abbrev w4DenseDomainSpec : Scheme.{u} := Spec (CommRingCat.of (OldVDense K))

/-- The six literal old coordinate readings on the universal pivot. -/
def w4ClosedGraph : w4PivotSpec K ⟶ w4AmbientSpec K :=
  Spec.map (CommRingCat.ofHom (ambientToE4 K))

instance w4ClosedGraph_isClosedImmersion : IsClosedImmersion (w4ClosedGraph K) :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (ambientToE4 K))
    (universal_w4_ratio_generation K)

/-- The actual old graph D(Pᵥ) mapped into this affine projective chart. -/
def w4DenseGraph : w4DenseDomainSpec K ⟶ w4AmbientSpec K :=
  Spec.map (CommRingCat.ofHom (w4ActualDenseGamma K))

private theorem specMap_appTop_ker {R S : CommRingCat.{u}} (f : R ⟶ S) :
    RingHom.ker (Spec.map f).appTop.hom =
      (RingHom.ker f.hom).comap (Scheme.ΓSpecIso R).hom.hom := by
  have h : (Spec.map f).appTop ≫ (Scheme.ΓSpecIso S).hom =
      (Scheme.ΓSpecIso R).hom ≫ f := by
    apply Spec.map_injective
    simpa only [Spec.map_comp, SpecMap_ΓSpecIso_hom] using
      (Scheme.toSpecΓ_naturality (Spec.map f)).symm
  rw [← RingHom.ker_equiv_comp _ (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv,
    RingEquiv.toRingHom_eq_coe, Iso.commRingCatIsoToRingEquiv_toRingHom,
    ← CommRingCat.hom_comp, h, CommRingCat.hom_comp, RingHom.comap_ker]

theorem w4DenseGraph_sameKernel [CharZero K] :
    (w4DenseGraph K).ker = (w4ClosedGraph K).ker := by
  rw [Scheme.ker_of_isAffine, Scheme.ker_of_isAffine]
  unfold w4DenseGraph w4ClosedGraph
  rw [specMap_appTop_ker, specMap_appTop_ker, CommRingCat.hom_ofHom,
    CommRingCat.hom_ofHom, universal_w4_exact_dense_kernel]

private theorem w4AffineImage_sameKernel [CharZero K] :
    (w4DenseGraph K).imageι.ker = (w4ClosedGraph K).ker := by
  exact (Scheme.IdealSheafData.ker_subschemeι (w4DenseGraph K).ker).trans
    (w4DenseGraph_sameKernel K)

/-- Actual affine scheme-theoretic image, remembering the map into the ambient chart. -/
def w4AffineImageIso [CharZero K] : w4PivotSpec K ≅ (w4DenseGraph K).image :=
  let e := IsClosedImmersion.lift (w4DenseGraph K).imageι (w4ClosedGraph K)
    (w4AffineImage_sameKernel K).le
  letI : IsIso e := IsClosedImmersion.isIso_lift _ _ (w4AffineImage_sameKernel K)
  asIso e

theorem w4AffineImageIso_over_ambient [CharZero K] :
    (w4AffineImageIso K).hom ≫ (w4DenseGraph K).imageι = w4ClosedGraph K :=
  IsClosedImmersion.lift_fac _ _ _

section ActualProjectiveCut
variable {D P : Scheme.{u}} (g : D ⟶ P)
variable (j : w4AmbientSpec K ⟶ P)

abbrev w4NativeGraphCut : Scheme.{u} := pullback g.imageι j
abbrev w4NativeGraphCutToAmbient : w4NativeGraphCut K g j ⟶ w4AmbientSpec K :=
  pullback.snd g.imageι j

variable [QuasiCompact g] [IsOpenImmersion j]
variable (d : w4DenseDomainSpec K ⟶ D)
variable (hd : IsPullback (w4DenseGraph K) d j g)

private theorem w4NativeGraphCut_kernel :
    (w4NativeGraphCutToAmbient K g j).ker = (w4DenseGraph K).ker := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  let W : (w4AmbientSpec K).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  change (w4NativeGraphCutToAmbient K g j).ker.ideal W = (w4DenseGraph K).ker.ideal W
  have hu : IsPullback (w4NativeGraphCutToAmbient K g j) (pullback.fst g.imageι j)
      j g.imageι := (IsPullback.of_hasPullback g.imageι j).flip
  rw [Scheme.ker_ideal_of_isPullback_of_isOpenImmersion g.imageι
      (w4NativeGraphCutToAmbient K g j) (pullback.fst g.imageι j) j hu W,
    Scheme.ker_ideal_of_isPullback_of_isOpenImmersion g (w4DenseGraph K) d j hd W]
  change ((g.ker.subschemeι).ker.ideal _).comap _ = _
  rw [Scheme.IdealSheafData.ker_subschemeι]

private theorem w4NativeGraphCut_sameKernel [CharZero K] :
    (w4NativeGraphCutToAmbient K g j).ker = (w4ClosedGraph K).ker :=
  (w4NativeGraphCut_kernel K g j d hd).trans (w4DenseGraph_sameKernel K)

/-- The literal fourth pivot is the chart cut out on the original graph image by j. -/
def w4NativeGraphCutIso [CharZero K] :
    w4PivotSpec K ≅ w4NativeGraphCut K g j :=
  let e := IsClosedImmersion.lift (w4NativeGraphCutToAmbient K g j)
    (w4ClosedGraph K) (w4NativeGraphCut_sameKernel K g j d hd).le
  letI : IsIso e := IsClosedImmersion.isIso_lift _ _
    (w4NativeGraphCut_sameKernel K g j d hd)
  asIso e

theorem w4NativeGraphCutIso_over_W4 [CharZero K] :
    (w4NativeGraphCutIso K g j d hd).hom ≫ w4NativeGraphCutToAmbient K g j =
      w4ClosedGraph K :=
  IsClosedImmersion.lift_fac _ _ _

def w4ChartToOriginalUniversalGraph [CharZero K] : w4PivotSpec K ⟶ g.image :=
  (w4NativeGraphCutIso K g j d hd).hom ≫ pullback.fst g.imageι j

instance w4ChartToOriginalUniversalGraph_open [CharZero K] :
    IsOpenImmersion (w4ChartToOriginalUniversalGraph K g j d hd) := by
  unfold w4ChartToOriginalUniversalGraph
  infer_instance

theorem w4ChartToOriginalUniversalGraph_range [CharZero K] :
    (w4ChartToOriginalUniversalGraph K g j d hd).opensRange =
      g.imageι ⁻¹ᵁ j.opensRange := by
  rw [w4ChartToOriginalUniversalGraph, Scheme.Hom.opensRange_comp_of_isIso,
    IsOpenImmersion.opensRange_pullback_fst_of_right]

theorem w4ChartToOriginalUniversalGraph_over_ambient [CharZero K] :
    w4ChartToOriginalUniversalGraph K g j d hd ≫ g.imageι =
      w4ClosedGraph K ≫ j := by
  unfold w4ChartToOriginalUniversalGraph
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  change (w4NativeGraphCutIso K g j d hd).hom ≫
    w4NativeGraphCutToAmbient K g j ≫ j = _
  simpa only [Category.assoc] using
    congrArg (fun f : w4PivotSpec K ⟶ w4AmbientSpec K => f ≫ j)
      (w4NativeGraphCutIso_over_W4 K g j d hd)

end ActualProjectiveCut

#print axioms w4ClosedGraph_isClosedImmersion
#print axioms w4DenseGraph_sameKernel
#print axioms w4AffineImageIso_over_ambient
#print axioms w4NativeGraphCutIso_over_W4
#print axioms w4ChartToOriginalUniversalGraph_open
#print axioms w4ChartToOriginalUniversalGraph_range
#print axioms w4ChartToOriginalUniversalGraph_over_ambient

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
end
