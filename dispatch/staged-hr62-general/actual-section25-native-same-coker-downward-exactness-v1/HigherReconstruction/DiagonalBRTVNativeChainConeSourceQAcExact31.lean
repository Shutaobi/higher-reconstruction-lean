import HigherReconstruction.DiagonalBRTVNativeQAcSourceRoofNullRefineJoin31
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceQAcRetainedFill31

/-! Actual right Hom exactness at the native cone projection.
The source fraction first represents x and is then refined for its
genuine zero obstruction. The existing signed filler retains that source. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeChainConeSource_qAcFill_of_obstructionZero31 {M A B : BoundedCoh R}
    (f : A ⟶ B) (x : (qAc R).obj M ⟶ (qAc R).obj (nativeShift31 A 1))
    (h : x ≫ (qAc R).map (actualNativeConeShiftMap31 f 1) =
      (qAc R).map (actualNativeConePredZeroChain31 M (nativeShift31 B 1))) :
    ∃ y : (qAc R).obj M ⟶ (qAc R).obj (chainCone31 f),
      y ≫ (qAc R).map (actualNativeChainConeSourceProjection31 f) = x := by
  obtain ⟨_,p,g,hp,hx,hn⟩ :=
    actualNativeQAc_sourceRoof_refineObstructionNull31 x (actualNativeConeShiftMap31 f 1) h
  obtain ⟨_,y,_,_,hy⟩ := actualNativeChainConeSource_qAcFill_retains31 f p hp g x hx hn
  exact ⟨y,hy⟩

#print axioms actualNativeChainConeSource_qAcFill_of_obstructionZero31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
