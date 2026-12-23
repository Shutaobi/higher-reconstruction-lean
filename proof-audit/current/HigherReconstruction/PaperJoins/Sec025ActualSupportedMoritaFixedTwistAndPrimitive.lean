import HigherReconstruction.KPPair
import HigherReconstruction.DiagonalSignedStandard
import HigherReconstruction.DiagonalPaintAtlas

/-! Keep the witnesses that the ordinary endpoint equivalence forgets:
the actual twist, its image by the supported Morita path, and the image of
its selected primitive summand in the same two-object table. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open PointRecovery PointRecovery.Morita DiagonalPowerBoxes
open Axis.MatrixBar Axis.MatrixBar.FirstJet
open Characteristic.Upper (Endk)
universe u v w
variable {k : Type u} [Field k] [CharZero k]
  {I I' : Type u} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type v} {J' : Type w} [Fintype J] [Fintype J']
  {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
  [Algebra k R₀] [Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
  {S : Singularity k R₀} {S' : Singularity k R₁}
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

namespace Singularity.Comparison
/-- Direction is the actual transported §2.5 `OnPerfect left right`.
There is deliberately no hypothesis that the unmarked Morita equivalence
takes either the untwisted point or its primitive to the other point.
No isolatedness or ambient full-category generation is used. -/
theorem originalOnPerfectSameTwistMarkedPrimitive25 (D : Split k I J) (E : Split k I' J')
    {e : R₀ ≃ₐ[k] Hyp D.potential} {e' : R₁ ≃ₐ[k] Hyp E.potential}
    (U : Singularity.Comparison D e S) (V : Singularity.Comparison E e' S')
    (nz : D.potential ≠ 0) (nz' : E.potential ≠ 0)
    (p : OnPerfect S.supported S'.supported) (Hh : Hoch.Standard.{u,u} k) :
    let C := D.normalized.chart
    let C' := E.normalized.chart
    let G : Route C.geometry C'.geometry :=
      (((U.restrict nz).some).trans (p.descend (U.eligible nz) (V.eligible nz'))).trans
        ((V.restrict nz').some).symm
    ∃ (W : Potential k D.normalized.T) (L Z' : C'.geometry.Obj),
      (∀ a : I', (G.center (C'.acting a)).val ⟨C.twist W,C.contains C.supported W⟩ = 0) ∧
      G.carries ⟨C.twist W,C.contains C.supported W⟩ L ∧
      G.carries (⟨D.normalized.blocks.primitiveTwist C.hb (C.change W) (-1),
        C.supported.retract (D.normalized.blocks.twistedSplit C.hb (C.change W) (-1))
          (C.contains C.supported W)⟩ : C.geometry.Obj) Z' ∧
      Retracts L.val (point C'.hb) ∧
      Table.Path (Morita.pair (algebraMap k (DiagonalPowerBoxes.R k I))
        (D.normalized.blocks.primitiveTwist C.hb (C.change W) (-1)) (C.twist W))
        (Morita.pair (algebraMap k (DiagonalPowerBoxes.R k I')) Z'.val L.val) ∧
      Nonempty (KS.Through Z'.val L.val Unit) ∧
      Zigzag (primitiveEnd D.normalized.blocks C.hb)
        (Endk (algebraMap k (DiagonalPowerBoxes.R k I')) Z'.val) ∧
      Zigzag (primitiveEnd D.normalized.blocks C.hb) (primitiveEnd E.normalized.blocks C'.hb) := by
  intro C C' G
  let A := (C.rawOf Hh.uniform).keller
  let A' := (C'.rawOf Hh.uniform).keller
  have nat := C.onGenerators_natural C' A.point A'.point (Hh.panels.large.trace G)
  obtain ⟨W,hW⟩ := C.chosen_simultaneous C' nat A.natural A'.natural
  obtain ⟨L,hL,rL⟩ := C.carried_small C' G ⟨C.twist W,C.contains C.supported W⟩ hW
  let O := C.change W
  let rc := D.normalized.blocks.twistedSplit C.hb O (-1)
  let Z : C.geometry.Obj := ⟨D.normalized.blocks.primitiveTwist C.hb O (-1),
    C.supported.retract rc (C.contains C.supported W)⟩
  let X₁ : C.geometry.Obj := ⟨C.twist W,C.contains C.supported W⟩
  obtain ⟨Z',hZ⟩ := G.total.1 Z
  have both : ∀ i : Bool, G.carries (if i then X₁ else Z) (if i then L else Z') := by
    rintro (_|_)
    · exact hZ
    · exact hL
  have F' := G.restrict (fun i : Bool => if i then X₁ else Z)
    (fun i : Bool => if i then L else Z') both
  change ((framed (algebraMap k (DiagonalPowerBoxes.R k I)) C.thick).dg.full
      (fun i : Bool => if i then X₁ else Z)).Path
    ((framed (algebraMap k (DiagonalPowerBoxes.R k I')) C'.thick).dg.full
      (fun i : Bool => if i then L else Z')) at F'
  rw [framed_pair,framed_pair] at F'
  have old := twist_link D.normalized.blocks C.hb O (-1)
  have here := pass rc F'
  refine ⟨W,L,Z',hW,hL,hZ,rL,F',here.2,old.trans here.1,?_⟩
  exact compare_at_point (I := I') (t := curvature C'.F)
    (T := Z'.val) (L := L.val) (K₀ := point C'.hb) (P₀ := E.normalized.blocks.primitive C'.hb)
    (U₀ := D.normalized.blocks.primitiveTwist C.hb O (-1)) (V₀ := C.twist W)
    (W₀ := D.normalized.blocks.primitive C.hb) (algebraMap k (DiagonalPowerBoxes.R k I))
    rc old F' (primitive_local D.normalized.blocks C.hb C.ad D.normalized.normal C.clean.2)
    (primitive_local E.normalized.blocks C'.hb C'.ad E.normalized.normal C'.clean.2)
    rL (E.normalized.blocks.generated C'.hb)

#print axioms originalOnPerfectSameTwistMarkedPrimitive25
end Singularity.Comparison
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
