import HROriginalKMFirstWireGlue
import HROriginalKMWholeUClosure
import D5GeoKMUniversalFirstActualVWholeBClosure

/-!
# Compare the first incidence gluing with the two actual affine closure kernels

The two affine closure rings here are kernels of the maps from the literal
u/v ambient polynomial charts to the original graph on D(A) and D(B),
respectively. The ambient projections and the entire reciprocal overlap
are preserved in the comparison with the incidence charts. The second
graph stage, the actual arc and completion, and T are not part of this lemma.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstClosure

open HROriginalWholeUClosure HROriginalFirstWire

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

abbrev uIdeal :=
  RingHom.ker ((algebraMap (OldUChart K) (WholeAOpen K)).comp (firstURawToChart K))

abbrev uClosure := FirstUProduct K ⧸ uIdeal K

variable (hV : Function.Injective (algebraMap (VOpen K) (VThenAOpen K)))

def uRingIso : uClosure K ≃+* FirstUProductCut K :=
  Ideal.quotEquivOfEq (wholeU_original_A_open_closure_kernel K hV)

def vRingIso : FirstVWholeBClosure K ≃+* FirstVProductCut K :=
  Ideal.quotEquivOfEq (firstVWholeBDense_ker K)

def uChartIso : Spec (.of (FirstUProductCut K)) ≅ Spec (.of (uClosure K)) where
  hom := Spec.map (uRingIso K hV).toCommRingCatIso.hom
  inv := Spec.map (uRingIso K hV).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

def vChartIso : Spec (.of (FirstVProductCut K)) ≅ Spec (.of (FirstVWholeBClosure K)) where
  hom := Spec.map (vRingIso K).toCommRingCatIso.hom
  inv := Spec.map (vRingIso K).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

theorem uChartIso_over_ambient :
    (uChartIso K hV).hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (uIdeal K))) =
      Spec.map (CommRingCat.ofHom (firstUProductCutRead K)) := by
  have h : CommRingCat.ofHom (Ideal.Quotient.mk (uIdeal K)) ≫ (uRingIso K hV).toCommRingCatIso.hom =
      CommRingCat.ofHom (firstUProductCutRead K) := by
    ext a
    exact Ideal.quotEquivOfEq_mk _ a
  change Spec.map (uRingIso K hV).toCommRingCatIso.hom ≫ _ = _
  rw [← Spec.map_comp, h]

theorem vChartIso_over_ambient :
    (vChartIso K).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker (firstVWholeBDenseRead K)))) =
      Spec.map (CommRingCat.ofHom (firstVProductCutRead K)) := by
  have h : CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker (firstVWholeBDenseRead K))) ≫
      (vRingIso K).toCommRingCatIso.hom = CommRingCat.ofHom (firstVProductCutRead K) := by
    ext a
    exact Ideal.quotEquivOfEq_mk _ a
  change Spec.map (vRingIso K).toCommRingCatIso.hom ≫ _ = _
  rw [← Spec.map_comp, h]

attribute [local instance] uLeg_open vLeg_open

abbrev closureULeg := uLeg K ≫ (uChartIso K hV).hom
abbrev closureVLeg := vLeg K ≫ (vChartIso K).hom

abbrev gluedClosure : Scheme.{u} := glued (closureULeg K hV) (closureVLeg K)

private theorem hom_ext_on_charts {W L R Z : Scheme.{u}}
    {f : W ⟶ L} {g : W ⟶ R} [IsOpenImmersion f] [IsOpenImmersion g]
    (m n : glued f g ⟶ Z)
    (hL : includeChart f g false ≫ m = includeChart f g false ≫ n)
    (hR : includeChart f g true ≫ m = includeChart f g true ≫ n) : m = n := by
  let C : Scheme.OpenCover (glued f g) :=
    Scheme.Cover.mkOfCovers Bool (side L R) (includeChart f g) (charts_cover f g)
      (includeChart_open f g)
  apply C.hom_ext
  intro b
  change includeChart f g b ≫ m = includeChart f g b ≫ n
  cases b
  · exact hL
  · exact hR

private def toClosure : firstWire K ⟶ gluedClosure K hV :=
  map (uLeg K) (vLeg K) (closureULeg K hV) (closureVLeg K) (𝟙 _)
    (uChartIso K hV).hom (vChartIso K).hom (by simp [closureULeg]) (by simp [closureVLeg])

private def fromClosure : gluedClosure K hV ⟶ firstWire K :=
  map (closureULeg K hV) (closureVLeg K) (uLeg K) (vLeg K) (𝟙 _)
    (uChartIso K hV).inv (vChartIso K).inv
    (by simp [closureULeg, Category.assoc]) (by simp [closureVLeg, Category.assoc])

private theorem toClosure_u :
    includeChart (uLeg K) (vLeg K) false ≫ toClosure K hV =
      (uChartIso K hV).hom ≫ includeChart (closureULeg K hV) (closureVLeg K) false :=
  map_left _ _ _ _ _ _ _ _ _

private theorem toClosure_v :
    includeChart (uLeg K) (vLeg K) true ≫ toClosure K hV =
      (vChartIso K).hom ≫ includeChart (closureULeg K hV) (closureVLeg K) true :=
  map_right _ _ _ _ _ _ _ _ _

private theorem fromClosure_u :
    includeChart (closureULeg K hV) (closureVLeg K) false ≫ fromClosure K hV =
      (uChartIso K hV).inv ≫ includeChart (uLeg K) (vLeg K) false :=
  map_left _ _ _ _ _ _ _ _ _

private theorem fromClosure_v :
    includeChart (closureULeg K hV) (closureVLeg K) true ≫ fromClosure K hV =
      (vChartIso K).inv ≫ includeChart (uLeg K) (vLeg K) true :=
  map_right _ _ _ _ _ _ _ _ _

def firstWireClosureIso : firstWire K ≅ gluedClosure K hV where
  hom := toClosure K hV
  inv := fromClosure K hV
  hom_inv_id := by
    apply hom_ext_on_charts
    · rw [← Category.assoc, toClosure_u, Category.assoc, fromClosure_u]
      simp
    · rw [← Category.assoc, toClosure_v, Category.assoc, fromClosure_v]
      simp
  inv_hom_id := by
    apply hom_ext_on_charts
    · rw [← Category.assoc, fromClosure_u, Category.assoc, toClosure_u]
      simp
    · rw [← Category.assoc, fromClosure_v, Category.assoc, toClosure_v]
      simp

theorem firstWireClosure_on_u :
    includeChart (uLeg K) (vLeg K) false ≫ (firstWireClosureIso K hV).hom =
      (uChartIso K hV).hom ≫ includeChart (closureULeg K hV) (closureVLeg K) false :=
  toClosure_u K hV

theorem firstWireClosure_on_v :
    includeChart (uLeg K) (vLeg K) true ≫ (firstWireClosureIso K hV).hom =
      (vChartIso K).hom ≫ includeChart (closureULeg K hV) (closureVLeg K) true :=
  toClosure_v K hV

theorem firstWireClosure_on_common :
    head (uLeg K) (vLeg K) ≫ (firstWireClosureIso K hV).hom =
      head (closureULeg K hV) (closureVLeg K) := by
  change head (uLeg K) (vLeg K) ≫ toClosure K hV = _
  rw [toClosure, map_head, Category.id_comp]

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstClosure

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstClosure

#print axioms uChartIso_over_ambient
#print axioms vChartIso_over_ambient
#print axioms firstWireClosureIso
#print axioms firstWireClosure_on_u
#print axioms firstWireClosure_on_v
#print axioms firstWireClosure_on_common
