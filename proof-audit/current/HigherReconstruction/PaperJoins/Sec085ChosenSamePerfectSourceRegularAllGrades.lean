import HigherReconstruction.PaperJoins.Sec085NativeRegularLiftOnGenuineFullSource
import HigherReconstruction.PaperJoins.Sec085InitialRawDisplayOfEntirePerfectFamily
import HigherReconstruction.PaperJoins.Sec085Keller410MarkedStrictFunctorAtSpecifiedAction

/-! The genuine Keller replacement is a choice made ONCE, not a
claim about every pre-existing choice of Perfect. This row binds the
*same* original regular object, edge, generator and native cofibration.
The only target input is ordinary Morita fibrancy and native coordinates.
The strict lift, its restriction, and the old H* map are outputs. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open CategoryTheory HHPrimitive.COS HHBarMap.DGSide Periodic PointRecovery.Morita
open Periodic.Cat
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 1400000
variable {k : Type} [Field k] {D : AlgebraDG k}
  (F : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))
  (K : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k)

structure ChosenPhysicalKellerRegularSource85 (D : AlgebraDG k) where
  q : (K.perf D).O
  generator : (K.perf D).G.Generator q
  edge : Edge D ((K.perf D).B.endDG q)
  regularTrivialCofibration : F.trivialCof (nativeLiftedMarkedBoothAction85
    (show KellerOneObjectAction85 D (K.perf D) from ⟨q,edge.f⟩))
  ownCones : ActualKellerSourceReadsOwnThreeArrowCones85 (K.perf D)
  span : ∀ X Z, DirectSum.IsInternal ((K.perf D).G.space k X Z)

variable {F K} (a : ChosenPhysicalKellerRegularSource85 F K D)
  {Y : Periodic.Cat.World.{0,1} k} (psi : KellerOneObjectAction85 D Y)

def actualSelectedKellerStrictRegularLiftAndAllGrades85
    (fib : F.MoritaFibrant (nativeOriginalLiftedWorld85 Y))
    (read : _root_.HigherReconstruction.Periodic.Cat.DG.GenuineOldPeriodicDGRead85 Y.B) :
    {g : KellerNativeMap85 (K.selectInitialSourceRawFlags85.perf D) Y //
      ∃ m : Y.G.Iso (g.obj a.q) psi.pt 0,
        g.obj a.q = psi.pt ∧ ∀ (i : ℤ) (h : H D i),
        m.transport i (g.graded.atDeg a.q a.q i
          ((K.perf D).B.cohom a.q a.q i (a.edge.f.onH i h))) =
          Y.B.cohom psi.pt psi.pt i (psi.act.onH i h)} := by
  let source : KellerOneObjectAction85 D (K.perf D) := ⟨a.q,a.edge.f⟩
  let g := actualNativeRegularLiftOnInitialSourceDisplay85 F source psi
    a.regularTrivialCofibration fib a.span a.ownCones read
  let m := actualAllGradesOfKellerLiteralArrow85
    (P:=K.selectInitialSourceRawFlags85.perf D) a.q a.edge g.val psi g.property
  exact ⟨g.val,m.val,congrArg (fun c : KellerOneObjectAction85 D Y => c.pt) g.property,m.property⟩

#print axioms actualSelectedKellerStrictRegularLiftAndAllGrades85
end HigherReconstruction.PeifferBar.Adjoined
end