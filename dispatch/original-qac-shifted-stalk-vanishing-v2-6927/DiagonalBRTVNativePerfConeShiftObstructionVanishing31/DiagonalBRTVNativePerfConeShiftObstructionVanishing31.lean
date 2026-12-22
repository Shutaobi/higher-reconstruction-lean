import HigherReconstruction.DiagonalBRTVNativeQAcProjectiveShiftedStalkVanishing31
import HigherReconstruction.DiagonalBRTVNativeDerivedConeVerdier31
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31

/-! One original perfect-cone denominator's high-degree obstruction
group is trivial, using its displayed projective cone and the actual
signed derived shifts. Neither a refinement of the denominator nor
fullness after qPerf is asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

theorem actualNativePerfConeShiftObstruction_subsingleton31
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
    {A B : FirstDerived R} (w : A ⟶ B)
    (P : BoundedCoh R) (hP : NativeBoundedProjective31 P)
    (display : (qAc R).obj P ≅ nativeDerivedCone31 w)
    (C : Coh R) (r : ℤ) (hr : -r < P.lower + 1) :
    Subsingleton ((nativeShiftDerivedFunctor31 R (-1)).obj (nativeDerivedCone31 w) ⟶
      (nativeShiftDerivedFunctor31 R r).obj ((qAc R).obj (SYStalk.StalkBounded.object C))) := by
  let Q := nativeShift31 P (-1)
  let Y := nativeShift31 (SYStalk.StalkBounded.object C) r
  have hQ : NativeBoundedProjective31 Q := nativeShiftProjective31 (-1) hP
  have hbound : -r < Q.lower := by
    change -r < P.lower - (-1)
    omega
  haveI : Subsingleton ((qAc R).obj Q ⟶ (qAc R).obj Y) :=
    actualNativeQAcProjectiveShiftedStalkHom_subsingleton31 hLift Q hQ C r hbound
  let i : (qAc R).obj Q ≅
      (nativeShiftDerivedFunctor31 R (-1)).obj (nativeDerivedCone31 w) :=
    (nativeShiftDerivedObjIso31 (-1) P).symm ≪≫
      (nativeShiftDerivedFunctor31 R (-1)).mapIso display
  let j := nativeShiftDerivedObjIso31 r (SYStalk.StalkBounded.object C)
  constructor
  intro f g
  apply (cancel_epi i.hom).mp
  apply (cancel_mono j.hom).mp
  exact Subsingleton.elim _ _

#print axioms actualNativePerfConeShiftObstruction_subsingleton31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
