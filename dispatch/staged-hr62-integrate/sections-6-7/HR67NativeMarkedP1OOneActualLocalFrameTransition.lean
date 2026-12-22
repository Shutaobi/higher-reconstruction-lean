import HigherReconstruction.HR67NativeMarkedP1OOneActualLocalFrames

/-! The two actual local isomorphisms of the same glued structure
are in the positive degree-one relation on their common chart.
This identifies the frames themselves, not just a rank or an
isomorphism between different underlying line modules. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite NativeActualRelativeSectionUnit
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (R : Type u) [CommRing R]

local instance nativeSameFMarkedP1OOneActualFrameTransitionChartOpen (b : Bool) :
    IsOpenImmersion (lineInclude R b) :=
  lineInclude_isOpen R b

local instance nativeSameFMarkedP1OOneActualFrameTransitionCommonRing (V : (lineCommon R).Opens) :
    CommRing (chartRing V) :=
  inferInstanceAs (CommRing ((lineCommon R).presheaf.obj (op V)))

theorem nativeSameFMarkedP1OOneActualLocalFrame_transition (W : (markedP1 R).Opens)
    (h₀ : W ≤ (lineInclude R false).opensRange) (h₁ : W ≤ (lineInclude R true).opensRange)
    (z : chartSections W (nativeSameFMarkedP1OOneGlued R)) :
    let d := nativeSameFMarkedP1OOneCommonIncl R
    let V := d ⁻¹ᵁ W
    (d.app W).hom ((nativeSameFMarkedP1OOneActualLocalFrame R false W h₀).hom z) =
      (nativeSameFMarkedP1OOneOverlapTransition R V : chartRing V) *
        (d.app W).hom ((nativeSameFMarkedP1OOneActualLocalFrame R true W h₁).hom z) := by
  let O := nativeStructureModule (markedP1 R)
  let D := nativeSameFMarkedP1OOneCommonPush R
  let d := nativeSameFMarkedP1OOneCommonIncl R
  let V := d ⁻¹ᵁ W
  let x : chartRing W := (nativeSameFMarkedP1OOneActualLocalFrame R false W h₀).hom z
  let y : chartRing W := (nativeSameFMarkedP1OOneActualLocalFrame R true W h₁).hom z
  let a := (nativeSameFMarkedP1OOneLeftFrame R).val.app (op W) z
  let b := (nativeSameFMarkedP1OOneRightFrame R).val.app (op W) z
  let u := nativeSameFMarkedP1OOneChartUnit R false
  let v := nativeSameFMarkedP1OOneChartUnit R true
  let l := nativeSameFMarkedP1OOneLeftOverlap R
  let r := nativeSameFMarkedP1OOneRightOverlapUntwisted R
  have hx : u.val.app (op W) x = a :=
    nativeSameFMarkedP1OOneActualLocalFrame_reads R false W h₀ z
  have hy : v.val.app (op W) y = b :=
    nativeSameFMarkedP1OOneActualLocalFrame_reads R true W h₁ z
  have L : (show chartRing V from l.val.app (op W) a) = (d.app W).hom x :=
    (congrArg (fun s : chartSections W (nativeSameFMarkedP1OOneChartPush R false) =>
        l.val.app (op W) s) hx.symm).trans
      (congrArg (fun k : O ⟶ D => k.val.app (op W) x) (nativeSameFMarkedP1OOneLeftChartUnit_overlap R))
  have H : (show chartRing V from r.val.app (op W) b) = (d.app W).hom y :=
    (congrArg (fun s : chartSections W (nativeSameFMarkedP1OOneChartPush R true) =>
        r.val.app (op W) s) hy.symm).trans
      (congrArg (fun k : O ⟶ D => k.val.app (op W) y)
        (nativeSameFMarkedP1OOneRightChartUnit_overlap_untwisted R))
  let t : chartRing V := nativeSameFMarkedP1OOneOverlapTransition R V
  change (d.app W).hom x = t * (d.app W).hom y
  calc
    _ = (show chartRing V from l.val.app (op W) a) := L.symm
    _ = t * (show chartRing V from r.val.app (op W) b) :=
      nativeSameFMarkedP1OOneGlued_positiveTransition_reads R W z
    _ = _ := congrArg (fun s : chartRing V => t * s) H

#print axioms nativeSameFMarkedP1OOneActualLocalFrame_transition
end HigherReconstruction.D5ActualAffine
end
