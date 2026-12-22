import HigherReconstruction.DiagonalBRTVNativeStalkConeShiftOutgoingSquare31

/-! Compare the actual normalized connecting arrow with the standard
projection of the literal cone of f[r]. This is a read in qAc only. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open SYStalk.StalkBounded
universe u
variable {R : Type u} [CommRing R]

def actualNativeStalkShiftedCokerLeg31 {M : Coh R} {B C : BoundedCoh R}
    (f : object M ⟶ B) (v : chainCone31 f ⟶ C) (r : ℤ) :
    chainCone31 (actualNativeConeShiftMap31 f r) ⟶ nativeShift31 C r :=
  (actualNativeChainConeShiftIso31 f r).hom ≫ actualNativeConeShiftMap31 v r

theorem actualNativeStalkShiftedCokerLeg_read31 {M : Coh R} {B C : BoundedCoh R}
    (f : object M ⟶ B) (v : chainCone31 f ⟶ C) (r : ℤ)
    (δ : (qAc R).obj (nativeShift31 C r) ⟶ (qAc R).obj (nativeShift31 (object M) (r+1)))
    (hδ : (qAc R).map (actualNativeConeShiftMap31 v r) ≫ δ =
      (qAc R).map (actualNativeConeShiftMap31 (actualNativeChainConeSourceProjection31 f) r) ≫
        (qAc R).map (actualNativeStalkShiftOneThenIso31 M r).hom) :
    (qAc R).map (actualNativeStalkShiftedCokerLeg31 f v r) ≫ δ =
      (qAc R).map (actualNativeChainConeSourceProjection31 (actualNativeConeShiftMap31 f r)) ≫
        (qAc R).map (actualNativeStalkConeShiftOutgoingTargetIso31 M r).hom := by
  have h := congrArg (fun z : chainCone31 (actualNativeConeShiftMap31 f r) ⟶
      nativeShift31 (object M) (r+1) => (qAc R).map z)
    (actualNativeStalkConeShiftOutgoingSquare_normalized31 (M:=M) f r)
  simp only [CategoryTheory.Functor.map_comp] at h
  unfold actualNativeStalkShiftedCokerLeg31
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc, hδ]
  exact h.symm

#print axioms actualNativeStalkShiftedCokerLeg31
#print axioms actualNativeStalkShiftedCokerLeg_read31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
