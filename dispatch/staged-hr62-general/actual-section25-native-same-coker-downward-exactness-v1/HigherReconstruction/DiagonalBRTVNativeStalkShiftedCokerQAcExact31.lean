import HigherReconstruction.DiagonalBRTVNativeChainConeSourceQAcExact31
import HigherReconstruction.DiagonalBRTVNativeStalkShiftedCokerLeg31

/-! For the exact shifted stalk triangle, the sole supplied vanishing is
Hom(M,P[r+1]) on its actual middle P. The derived cone lift is on the
very same M and its source refinement; no alternate qAc model is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open SYStalk.StalkBounded
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeStalkShiftedCoker_postHits_of_middleHomSubsingleton31
    {M C : BoundedCoh R} {A B : Coh R}
    (f : object A ⟶ object B) (v : chainCone31 f ⟶ C) (r : ℤ)
    (δ : (qAc R).obj (nativeShift31 C r) ⟶ (qAc R).obj (nativeShift31 (object A) (r+1)))
    (hδ : (qAc R).map (actualNativeStalkShiftedCokerLeg31 f v r) ≫ δ =
      (qAc R).map (actualNativeChainConeSourceProjection31 (actualNativeConeShiftMap31 f r)) ≫
        (qAc R).map (actualNativeStalkConeShiftOutgoingTargetIso31 A r).hom)
    (hV : Subsingleton ((qAc R).obj M ⟶ (qAc R).obj (nativeShift31 (object B) (r+1)))) :
    Function.Surjective (fun b : (qAc R).obj M ⟶ (qAc R).obj (nativeShift31 C r) => b ≫ δ) := by
  intro x
  let A' := nativeShift31 (object A) r
  let B' := nativeShift31 (object B) r
  let f' : A' ⟶ B' := actualNativeConeShiftMap31 f r
  let eA := (qAc R).mapIso (actualNativeStalkConeShiftOutgoingTargetIso31 A r)
  let eB := (qAc R).mapIso (actualNativeStalkConeShiftOutgoingTargetIso31 B r)
  let x' : (qAc R).obj M ⟶ (qAc R).obj (nativeShift31 A' 1) := x ≫ eA.inv
  letI := hV
  have hzero : x' ≫ (qAc R).map (actualNativeConeShiftMap31 f' 1) =
      (qAc R).map (actualNativeConePredZeroChain31 M (nativeShift31 B' 1)) := by
    apply (cancel_mono eB.hom).mp
    exact Subsingleton.elim _ _
  obtain ⟨y,hy⟩ := actualNativeChainConeSource_qAcFill_of_obstructionZero31 f' x' hzero
  refine ⟨y ≫ (qAc R).map (actualNativeStalkShiftedCokerLeg31 f v r),?_⟩
  change (y ≫ (qAc R).map (actualNativeStalkShiftedCokerLeg31 f v r)) ≫ δ = x
  rw [CategoryTheory.Category.assoc,hδ,← CategoryTheory.Category.assoc,hy]
  change (x ≫ eA.inv) ≫ eA.hom = x
  rw [CategoryTheory.Category.assoc, Iso.inv_hom_id, CategoryTheory.Category.comp_id]

#print axioms actualNativeStalkShiftedCoker_postHits_of_middleHomSubsingleton31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
