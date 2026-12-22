import HigherReconstruction.DiagonalSelectedRectifiedEdges
import HigherReconstruction.KQAssembled
import HigherReconstruction.KTRoof
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open DiagonalTower DiagonalDGA PointRecovery.Morita
open Characteristic.K Characteristic.K.HExt Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalMixed
open BarTriangular BarVariation BarCoderivation HHPrimitive
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6500

private def reverse {k : Type} [Field k] {X Y : COS.AlgebraDG k} :
    COS.Zigzag X Y → COS.Zigzag Y X
  | .nil _ => .nil _
  | .fwd p f => ((.nil _ : COS.Zigzag _ _).bwd f).concat (reverse p)
  | .bwd p f => ((.nil _ : COS.Zigzag _ _).fwd f).concat (reverse p)

section
variable {k : Type} [Field k] {O A I : Type} [Fintype I] [DecidableEq I] {J : ℤ → Type}
  [∀ n, Fintype (J n)] {H : Incidence A O} {x : O}
  (P : AnchoredArrow k A (Sigma J) H x) (g : A → ℤ)
  (V : P.Valid g (susp J)) (S : SideData k I false J) (hs : S.FullValid P.source)
  (cm : Minimal (g ∘ (Subtype.val : HomLabel H x x → A)) P.target)
  (M : PointRecovery.Morita.Category.{0,0,1} k) (e : M.Obj)
  (E : RectifiedOne P g V S hs M e)
  {R : Type} [CommRing R] [Algebra k R] [IsLocalRing R]
  (T : Singularity k R) (f : Fibre k R S.f) (source : Singularity.FullSource f T)
  (nz : S.f ≠ 0) (h : S.f ∈ IsLocalRing.maximalIdeal (FormalDiagonalHessian.P k I)^2)

/-- A strict marked dg zigzag constructed on the original full Koszul
stabilization and the named object in the same common rectifier.
The actual regular object at the source is transported using FullSource,
before deleting any quadratic variables. -/
def markedPath :
    COS.Zigzag (Assemble.dg (T.supported.dg.atLabel T.marked)) (Assemble.dg (M.dg.atLabel e)) :=
  (reverse (source.full_right nz h hs.split).some).concat (RectifiedOne.path P g V S hs M e E cm)

theorem markedPath_read :
    Assemble.Marks M.dg e (markedPath P g V S hs cm M e E T f source nz h) :=
  Assemble.read_marked _

/-- Invoke only the single-generator dg Yoneda/Perf realization of the
actual strict endomorphism path. No paired Morita statement, density,
or different marked object is taken as a parameter. Its source is the
enhanced support category of the actual regular mark. -/
def oneRoof
    (lift : (q : COS.Zigzag (Assemble.dg (T.supported.dg.atLabel T.marked))
                          (Assemble.dg (M.dg.atLabel e))) →
      Assemble.Marks M.dg e q → Singularity.PointedRoof T M e) :
    Singularity.PointedRoof T M e :=
  lift (markedPath P g V S hs cm M e E T f source nz h)
    (markedPath_read P g V S hs cm M e E T f source nz h)

#print axioms markedPath
#print axioms markedPath_read
#print axioms oneRoof
end
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
