import HigherReconstruction.HR67NativeMarkedP1OOneGluedTransitionReads
import HigherReconstruction.HR67NativeMarkedP1OOneGluedLocalProjectionIsos
import D5ActualAtlasSectionsRestriction

/-! The actual glued sheaf is trivialized over each original chart.
For every open contained in that chart, the frame is the actual
projection followed by the inverse actual structure-section map.
The frame is linear over the actual scalar ring and commutes with
all smaller-open restrictions. Thus the genuine covering charts
give rank-one local frames on the same sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (R : Type u) [CommRing R]

local instance nativeSameFMarkedP1OOneActualLocalFrameChartOpen (b : Bool) :
    IsOpenImmersion (lineInclude R b) :=
  lineInclude_isOpen R b

def nativeSameFMarkedP1OOneChartProjection (b : Bool) :
    nativeSameFMarkedP1OOneGlued R ⟶ nativeSameFMarkedP1OOneChartPush R b :=
  match b with
  | false => nativeSameFMarkedP1OOneLeftFrame R
  | true => nativeSameFMarkedP1OOneRightFrame R

private theorem nativeSameFMarkedP1OOneChartProjection_evaluated_isIso
    (b : Bool) (W : (markedP1 R).Opens) (hW : W ≤ (lineInclude R b).opensRange) :
    IsIso ((nativeSameFMarkedP1OOneEvaluation R W).map (nativeSameFMarkedP1OOneChartProjection R b)) := by
  cases b
  · exact nativeSameFMarkedP1OOneLeftFrame_evaluated_isIso R W hW
  · exact nativeSameFMarkedP1OOneRightFrame_evaluated_isIso R W hW

private theorem nativeSameFMarkedP1OOneChartUnit_evaluated_isIso
    (b : Bool) (W : (markedP1 R).Opens) (hW : W ≤ (lineInclude R b).opensRange) :
    IsIso ((nativeSameFMarkedP1OOneEvaluation R W).map (nativeSameFMarkedP1OOneChartUnit R b)) := by
  let E := nativeSameFMarkedP1OOneEvaluation R W
  let S := (markedP1 R).ringCatSheaf.val.obj (op W)
  let F := forget (ModuleCat.{u} S)
  let f := nativeSameFMarkedP1OOneChartUnit R b
  letI : IsIso ((lineInclude R b).app W) := (lineInclude R b).isIso_app W hW
  have read : F.map (E.map f) = (forget CommRingCat.{u}).map ((lineInclude R b).app W) := by
    funext x
    rfl
  haveI : IsIso (F.map (E.map f)) := by
    rw [read]
    infer_instance
  exact isIso_of_reflects_iso (E.map f) F

def nativeSameFMarkedP1OOneActualLocalFrame
    (b : Bool) (W : (markedP1 R).Opens) (hW : W ≤ (lineInclude R b).opensRange) :
    (nativeSameFMarkedP1OOneEvaluation R W).obj (nativeSameFMarkedP1OOneGlued R) ≅
      (nativeSameFMarkedP1OOneEvaluation R W).obj (nativeStructureModule (markedP1 R)) := by
  let E := nativeSameFMarkedP1OOneEvaluation R W
  letI : IsIso (E.map (nativeSameFMarkedP1OOneChartProjection R b)) :=
    nativeSameFMarkedP1OOneChartProjection_evaluated_isIso R b W hW
  letI : IsIso (E.map (nativeSameFMarkedP1OOneChartUnit R b)) :=
    nativeSameFMarkedP1OOneChartUnit_evaluated_isIso R b W hW
  exact (asIso (E.map (nativeSameFMarkedP1OOneChartProjection R b))).trans
    (asIso (E.map (nativeSameFMarkedP1OOneChartUnit R b))).symm

private theorem nativeSameFMarkedP1OOneActualLocalFrame_square
    (b : Bool) (W : (markedP1 R).Opens) (hW : W ≤ (lineInclude R b).opensRange) :
    (nativeSameFMarkedP1OOneActualLocalFrame R b W hW).hom ≫
        (nativeSameFMarkedP1OOneEvaluation R W).map (nativeSameFMarkedP1OOneChartUnit R b) =
      (nativeSameFMarkedP1OOneEvaluation R W).map (nativeSameFMarkedP1OOneChartProjection R b) := by
  let E := nativeSameFMarkedP1OOneEvaluation R W
  let p := E.map (nativeSameFMarkedP1OOneChartProjection R b)
  let u := E.map (nativeSameFMarkedP1OOneChartUnit R b)
  letI : IsIso u := nativeSameFMarkedP1OOneChartUnit_evaluated_isIso R b W hW
  let I := asIso u
  change (p ≫ I.inv) ≫ I.hom = p
  calc
    _ = p ≫ (I.inv ≫ I.hom) := Category.assoc p I.inv I.hom
    _ = p ≫ 𝟙 (E.obj (nativeSameFMarkedP1OOneChartPush R b)) :=
      congrArg (fun k : End (E.obj (nativeSameFMarkedP1OOneChartPush R b)) => p ≫ k) I.inv_hom_id
    _ = _ := Category.comp_id p

theorem nativeSameFMarkedP1OOneActualLocalFrame_reads
    (b : Bool) (W : (markedP1 R).Opens) (hW : W ≤ (lineInclude R b).opensRange)
    (z : chartSections W (nativeSameFMarkedP1OOneGlued R)) :
    (nativeSameFMarkedP1OOneChartUnit R b).val.app (op W)
      ((nativeSameFMarkedP1OOneActualLocalFrame R b W hW).hom z) =
      (nativeSameFMarkedP1OOneChartProjection R b).val.app (op W) z :=
  congrArg (fun k :
      (nativeSameFMarkedP1OOneEvaluation R W).obj (nativeSameFMarkedP1OOneGlued R) ⟶
        (nativeSameFMarkedP1OOneEvaluation R W).obj (nativeSameFMarkedP1OOneChartPush R b) => k z)
    (nativeSameFMarkedP1OOneActualLocalFrame_square R b W hW)

theorem nativeSameFMarkedP1OOneActualLocalFrame_naturality
    (b : Bool) (W V : (markedP1 R).Opens) (h : V ≤ W) (hW : W ≤ (lineInclude R b).opensRange)
    (z : chartSections W (nativeSameFMarkedP1OOneGlued R)) :
    nativeActualSectionsRestriction W V h (nativeStructureModule (markedP1 R))
        ((nativeSameFMarkedP1OOneActualLocalFrame R b W hW).hom z) =
      (nativeSameFMarkedP1OOneActualLocalFrame R b V (h.trans hW)).hom
        (nativeActualSectionsRestriction W V h (nativeSameFMarkedP1OOneGlued R) z) := by
  let O := nativeStructureModule (markedP1 R)
  let L := nativeSameFMarkedP1OOneGlued R
  let M := nativeSameFMarkedP1OOneChartPush R b
  let p := nativeSameFMarkedP1OOneChartProjection R b
  let u := nativeSameFMarkedP1OOneChartUnit R b
  let rO := nativeActualSectionsRestriction W V h O
  let rL := nativeActualSectionsRestriction W V h L
  let rM := nativeActualSectionsRestriction W V h M
  let x : chartSections W O := (nativeSameFMarkedP1OOneActualLocalFrame R b W hW).hom z
  let y : chartSections V O := (nativeSameFMarkedP1OOneActualLocalFrame R b V (h.trans hW)).hom (rL z)
  let F := nativeSameFMarkedP1OOneEvaluation R V
  letI : IsIso (F.map u) := nativeSameFMarkedP1OOneChartUnit_evaluated_isIso R b V (h.trans hW)
  have inj : Function.Injective (fun v : chartSections V O => u.val.app (op V) v) :=
    (asIso (F.map u)).toLinearEquiv.injective
  have readW : u.val.app (op W) x = p.val.app (op W) z :=
    nativeSameFMarkedP1OOneActualLocalFrame_reads R b W hW z
  have readV : u.val.app (op V) y = p.val.app (op V) (rL z) :=
    nativeSameFMarkedP1OOneActualLocalFrame_reads R b V (h.trans hW) (rL z)
  apply inj
  change u.val.app (op V) (rO x) = u.val.app (op V) y
  calc
    _ = rM (u.val.app (op W) x) := PresheafOfModules.naturality_apply u.val (homOfLE h).op x
    _ = rM (p.val.app (op W) z) := congrArg rM readW
    _ = p.val.app (op V) (rL z) := (PresheafOfModules.naturality_apply p.val (homOfLE h).op z).symm
    _ = _ := readV.symm

theorem nativeSameFMarkedP1OOneActualLocalFrames_cover (x : markedP1 R) :
    ∃ b : Bool, x ∈ (lineInclude R b).opensRange := by
  obtain ⟨b, y, hy⟩ := lineChart_cover R x
  exact ⟨b, ⟨y, hy⟩⟩

#print axioms nativeSameFMarkedP1OOneActualLocalFrame
#print axioms nativeSameFMarkedP1OOneActualLocalFrame_reads
#print axioms nativeSameFMarkedP1OOneActualLocalFrame_naturality
#print axioms nativeSameFMarkedP1OOneActualLocalFrames_cover
end HigherReconstruction.D5ActualAffine
end
