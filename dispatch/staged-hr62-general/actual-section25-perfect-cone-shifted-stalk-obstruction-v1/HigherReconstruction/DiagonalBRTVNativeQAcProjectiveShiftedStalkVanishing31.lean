import HigherReconstruction.DiagonalBRTVNativeShiftedStalkDisjointChain31
import HigherReconstruction.DiagonalBRTVNativeProjectiveQAcHomOntoStacks0649_31

/-! Lift through the existing named ordinary bounded-projective
corridor on qAc. No comparison between different singular categories
is used; the strict maps vanish by the actual signed support. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeQAcProjectiveShiftedStalkHom_subsingleton31
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
    (P : BoundedCoh R) (hP : NativeBoundedProjective31 P)
    (C : Coh R) (r : ℤ) (hr : -r < P.lower) :
    Subsingleton ((qAc R).obj P ⟶
      (qAc R).obj (nativeShift31 (SYStalk.StalkBounded.object C) r)) := by
  let Y := nativeShift31 (SYStalk.StalkBounded.object C) r
  let hMap := nativeBoundedProjectiveQAcHomOnto_of_Stacks0649_31 hLift
  haveI : Subsingleton (P ⟶ Y) := actualNativeShiftedStalk_chainHom_subsingleton31 P C r hr
  constructor
  intro f g
  obtain ⟨f', hf⟩ := hMap hP f
  obtain ⟨g', hg⟩ := hMap hP g
  exact hf.symm.trans
    ((congrArg (fun u : P ⟶ Y => (qAc R).map u) (Subsingleton.elim f' g')).trans hg)

#print axioms actualNativeQAcProjectiveShiftedStalkHom_subsingleton31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
