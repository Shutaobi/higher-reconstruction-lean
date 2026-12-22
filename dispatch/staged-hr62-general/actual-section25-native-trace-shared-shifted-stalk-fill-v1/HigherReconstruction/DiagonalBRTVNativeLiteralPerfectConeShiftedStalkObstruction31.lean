import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31
import HigherReconstruction.DiagonalBRTVNativeQAcProjectiveShiftedStalkVanishing31

/-! The source of the obstruction is the shift of the literal chain
cone, not a replacement derived cone. Transport only its given
projective display, using the same signed first-derived shift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeLiteralPerfectConeShiftedStalkHom_subsingleton31
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
    {A B : BoundedCoh R} (f : A ⟶ B)
    (P : BoundedCoh R) (hP : NativeBoundedProjective31 P)
    (display : (qAc R).obj P ≅ (qAc R).obj (chainCone31 f))
    (C : Coh R) (r : ℤ) (hr : -r < P.lower + 1) :
    Subsingleton ((qAc R).obj (nativeShift31 (chainCone31 f) (-1)) ⟶
      (qAc R).obj (nativeShift31 (SYStalk.StalkBounded.object C) r)) := by
  let W := nativeShift31 P (-1)
  let Y := nativeShift31 (SYStalk.StalkBounded.object C) r
  have hW : NativeBoundedProjective31 W := nativeShiftProjective31 (-1) hP
  have hbound : -r < W.lower := by
    change -r < P.lower - (-1)
    omega
  haveI : Subsingleton ((qAc R).obj W ⟶ (qAc R).obj Y) :=
    actualNativeQAcProjectiveShiftedStalkHom_subsingleton31 hLift W hW C r hbound
  let i : (qAc R).obj W ≅ (qAc R).obj (nativeShift31 (chainCone31 f) (-1)) :=
    (nativeShiftDerivedObjIso31 (-1) P).symm ≪≫
      ((nativeShiftDerivedFunctor31 R (-1)).mapIso display ≪≫
        nativeShiftDerivedObjIso31 (-1) (chainCone31 f))
  constructor
  intro a b
  apply (cancel_epi i.hom).mp
  exact Subsingleton.elim _ _

#print axioms actualNativeLiteralPerfectConeShiftedStalkHom_subsingleton31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
