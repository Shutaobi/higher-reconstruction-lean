import HigherReconstruction.DiagonalBRTVNativeLiteralPerfectConeShiftedStalkObstruction31
import HigherReconstruction.DiagonalBRTVNativeChainConePredecessorQAcDerivedFill31

/-! For one actual generator, its literal shifted predecessor detects a
vanishing obstruction on the one prescribed shifted stalk. The lift and
its equality are in qAc, for arbitrary first-derived input arrows. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

def NativeQAcShiftedStalkPostHits31 {A B : BoundedCoh R} (f : A ⟶ B) (bound : ℤ) : Prop :=
  ∀ (C : Coh R) (r : ℤ), -r < bound →
    Function.Surjective (fun t : (qAc R).obj B ⟶
      (qAc R).obj (nativeShift31 (SYStalk.StalkBounded.object C) r) =>
        (qAc R).map f ≫ t)

theorem actualNativePerfectCone_shiftedStalkPostHits31
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
    {A B : BoundedCoh R} (f : A ⟶ B) (hf : (perfectCone31 R) f) :
    ∃ bound : ℤ, NativeQAcShiftedStalkPostHits31 f bound := by
  have hperfect : FirstDerivedPerfect31 ((qAc R).obj (chainCone31 f)) := hf
  obtain ⟨P,hP,⟨display⟩⟩ := hperfect
  refine ⟨P.lower + 1, ?_⟩
  intro C r hr c
  let V := nativeShift31 (chainCone31 f) (-1)
  let Y := nativeShift31 (SYStalk.StalkBounded.object C) r
  let p : V ⟶ A := actualNativeChainConePredecessorProjection31 f
  haveI : Subsingleton ((qAc R).obj V ⟶ (qAc R).obj Y) :=
    actualNativeLiteralPerfectConeShiftedStalkHom_subsingleton31 hLift f P hP display C r hr
  have hz : (qAc R).map p ≫ c = (qAc R).map (actualNativeConePredZeroChain31 V Y) :=
    Subsingleton.elim _ _
  exact actualNativeConePred_qAcDerivedFill31 f c hz

#print axioms actualNativePerfectCone_shiftedStalkPostHits31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
