import HigherReconstruction.DiagonalBRTVLiteralJointProjectedDoubleConeProject21
import HigherReconstruction.DiagonalBRTVLiteralJointProjectedDoubleConeInclude21

/-! The same inclusion followed by the same projection is exactly
the identity of the same signed J'[1], before localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain Cochain)

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private theorem literalJointProjectedChain_ext21 {X Y : Cochain.{u,u} R} {f g : Chain X Y}
    (e : ∀ i x, f.app i x = g.app i x) : f = g := by
  have he : f.app = g.app := funext (fun i => LinearMap.ext (e i))
  cases f
  cases g
  cases he
  rfl

theorem literalJointProjectedDoubleCone_include_project21 :
    literalJointProjectedDoubleConeInclude21 s J' S' top g ≫
      literalJointProjectedDoubleConeProject21 s J' S' top g = 𝟙 (nativeShift31 (object J') 1) := by
  let C := literalJointProjectedDoubleCone21 s J' S' top g
  let J := object J'
  change Chain.comp
    (show Chain C.cochain (nativeShift31 J 1).cochain from
      literalJointProjectedDoubleConeProject21 s J' S' top g)
    (show Chain (nativeShift31 J 1).cochain C.cochain from
      literalJointProjectedDoubleConeInclude21 s J' S' top g) =
    Chain.id (nativeShift31 J 1).cochain
  apply literalJointProjectedChain_ext21
  intro i z
  let p := literalJointCohStalkSecond21 (s.entryCok T.down) J'
  let q := literalJointCohStalkLastIn21 (s.entryCok T.down) J'
  let A := object (s.entryCok Q.down)
  let j : Chain A.cochain (object J').cochain :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=J') top.i
  change p.app (i+1) (q.app (i+1) z) - j.app (i+1) 0 = z
  have hJ : p.app (i+1) (q.app (i+1) z) = z :=
    literalJointCohStalkSecond_lastIn21 (s.entryCok T.down) J' (i+1) z
  rw [hJ, map_zero, sub_zero]

#print axioms literalJointProjectedDoubleCone_include_project21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
