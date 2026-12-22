import HROriginalKMFirstWireGlue
import HROriginalKMWholeUResolved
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

open HROriginalWholeUClosure HROriginalWholeUResolved HROriginalFirstWire

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

abbrev uIdeal :=
  RingHom.ker ((algebraMap (OldUChart K) (WholeAOpen K)).comp (firstURawToChart K))

abbrev uClosure := FirstUProduct K ⧸ uIdeal K

def uRingIso : uClosure K ≃+* FirstUProductCut K :=
  Ideal.quotEquivOfEq (actual_wholeU_original_A_open_closure_kernel K)

def vRingIso : FirstVWholeBClosure K ≃+* FirstVProductCut K :=
  Ideal.quotEquivOfEq (firstVWholeBDense_ker K)

def uChartIso : Spec (.of (FirstUProductCut K)) ≅ Spec (.of (uClosure K)) where
  hom := Spec.map (uRingIso K).toCommRingCatIso.hom
  inv := Spec.map (uRingIso K).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

def vChartIso : Spec (.of (FirstVProductCut K)) ≅ Spec (.of (FirstVWholeBClosure K)) where
  hom := Spec.map (vRingIso K).toCommRingCatIso.hom
  inv := Spec.map (vRingIso K).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

theorem uChartIso_over_ambient :
    (uChartIso K).hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (uIdeal K))) =
      Spec.map (CommRingCat.ofHom (firstUProductCutRead K)) := by
  have h : CommRingCat.ofHom (Ideal.Quotient.mk (uIdeal K)) ≫ (uRingIso K).toCommRingCatIso.hom =
      CommRingCat.ofHom (firstUProductCutRead K) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact Ideal.quotEquivOfEq_mk (actual_wholeU_original_A_open_closure_kernel K) a
  change Spec.map (uRingIso K).toCommRingCatIso.hom ≫ _ = _
  rw [← Spec.map_comp, h]

theorem vChartIso_over_ambient :
    (vChartIso K).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker (firstVWholeBDenseRead K)))) =
      Spec.map (CommRingCat.ofHom (firstVProductCutRead K)) := by
  have h : CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker (firstVWholeBDenseRead K))) ≫
      (vRingIso K).toCommRingCatIso.hom = CommRingCat.ofHom (firstVProductCutRead K) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact Ideal.quotEquivOfEq_mk (firstVWholeBDense_ker K) a
  change Spec.map (vRingIso K).toCommRingCatIso.hom ≫ _ = _
  rw [← Spec.map_comp, h]

attribute [local instance] uLeg_open vLeg_open

abbrev closureULeg := uLeg K ≫ (uChartIso K).hom
abbrev closureVLeg := vLeg K ≫ (vChartIso K).hom

abbrev gluedClosure : Scheme.{u} := glued (closureULeg K) (closureVLeg K)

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

private def toClosure : firstWire K ⟶ gluedClosure K :=
  map (uLeg K) (vLeg K) (closureULeg K) (closureVLeg K) (𝟙 _)
    (uChartIso K).hom (vChartIso K).hom (by simp [closureULeg]) (by simp [closureVLeg])

private def fromClosure : gluedClosure K ⟶ firstWire K :=
  map (closureULeg K) (closureVLeg K) (uLeg K) (vLeg K) (𝟙 _)
    (uChartIso K).inv (vChartIso K).inv
    (by simp [closureULeg, Category.assoc]) (by simp [closureVLeg, Category.assoc])

private theorem toClosure_u :
    includeChart (uLeg K) (vLeg K) false ≫ toClosure K =
      (uChartIso K).hom ≫ includeChart (closureULeg K) (closureVLeg K) false :=
  map_left _ _ _ _ _ _ _ _ _

private theorem toClosure_v :
    includeChart (uLeg K) (vLeg K) true ≫ toClosure K =
      (vChartIso K).hom ≫ includeChart (closureULeg K) (closureVLeg K) true :=
  map_right _ _ _ _ _ _ _ _ _

private theorem fromClosure_u :
    includeChart (closureULeg K) (closureVLeg K) false ≫ fromClosure K =
      (uChartIso K).inv ≫ includeChart (uLeg K) (vLeg K) false :=
  map_left _ _ _ _ _ _ _ _ _

private theorem fromClosure_v :
    includeChart (closureULeg K) (closureVLeg K) true ≫ fromClosure K =
      (vChartIso K).inv ≫ includeChart (uLeg K) (vLeg K) true :=
  map_right _ _ _ _ _ _ _ _ _

def firstWireClosureIso : firstWire K ≅ gluedClosure K where
  hom := toClosure K
  inv := fromClosure K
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
    includeChart (uLeg K) (vLeg K) false ≫ (firstWireClosureIso K).hom =
      (uChartIso K).hom ≫ includeChart (closureULeg K) (closureVLeg K) false :=
  toClosure_u K

theorem firstWireClosure_on_v :
    includeChart (uLeg K) (vLeg K) true ≫ (firstWireClosureIso K).hom =
      (vChartIso K).hom ≫ includeChart (closureULeg K) (closureVLeg K) true :=
  toClosure_v K

theorem firstWireClosure_on_common :
    head (uLeg K) (vLeg K) ≫ (firstWireClosureIso K).hom =
      head (closureULeg K) (closureVLeg K) := by
  change head (uLeg K) (vLeg K) ≫ toClosure K = _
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
