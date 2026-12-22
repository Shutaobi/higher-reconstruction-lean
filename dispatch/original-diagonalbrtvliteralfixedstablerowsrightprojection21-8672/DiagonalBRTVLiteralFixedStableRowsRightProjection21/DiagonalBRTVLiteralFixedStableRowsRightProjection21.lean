import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsNativeRoof21
import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeRightCompare21

/-! The original fixed right square before localization. On its actual W,
use the specified bottom projection, not just an arbitrary pushout desc.
The top comparison ends at the same S'[0]; no projectivity or Dist. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain Cochain)

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalFixedStableRowsTopStalkProjection21 :
    ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J') top.i ⟶ object S' :=
  ordinaryStalkConeProjection31 (A:=s.entryCok Q.down) (B:=J') (C:=S')
    top.i top.p top.zero

theorem literalFixedStableRowsTopStalkProjection_quasi21 :
    (quasiIso R) (literalFixedStableRowsTopStalkProjection21 s J' S' top) :=
  ordinaryStalkConeProjection_quasi31 (A:=s.entryCok Q.down) (B:=J') (C:=S')
    top.i top.p top.zero top.inj top.onto (fun z hz => (top.exactness z).mp hz)

private theorem literalFixedStableRowsRightChain_ext21 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  have he : f.app = g.app := funext (fun n => LinearMap.ext (h n))
  cases f
  cases g
  cases he
  rfl

theorem literalFixedStableRowsJointToW_rightProjection21 :
    literalFixedStableRowsJointToW21 s J' W S' top bot g b' hl hr ≫
        (show object W ⟶ object S' from SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p) =
      literalJointStalkConeRightCompare21 s J' S' top g ≫
        literalFixedStableRowsTopStalkProjection21 s J' S' top := by
  let E := literalJointRelationStalkCone21 s J' S' top g
  let J := ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J') top.i
  let π : Chain E.cochain (object W).cochain :=
    literalFixedStableRowsJointToW21 s J' W S' top bot g b' hl hr
  let p : Chain (object W).cochain (object S').cochain :=
    SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
  let v : Chain E.cochain J.cochain := literalJointStalkConeRightCompare21 s J' S' top g
  let ε : Chain J.cochain (object S').cochain := literalFixedStableRowsTopStalkProjection21 s J' S' top
  change Chain.comp p π = Chain.comp ε v
  apply literalFixedStableRowsRightChain_ext21
  intro n z
  by_cases hn : n = 0
  · subst n
    rcases z with ⟨⟨y,j⟩,x⟩
    change bot.p (bot.i y + b' j) = top.p j
    rw [map_add, bot.zero y, hr j, zero_add]
  · exact @Subsingleton.elim ((SYStalk.StalkComplex.single S').X n)
      (SYStalk.StalkComplex.nonzero_degree_trivial S' n hn) _ _

#print axioms literalFixedStableRowsTopStalkProjection21
#print axioms literalFixedStableRowsTopStalkProjection_quasi21
#print axioms literalFixedStableRowsJointToW_rightProjection21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
