import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsNativeRoof21
import HigherReconstruction.DiagonalBRTVLiteralJointStalkProductSplitting21
import HigherReconstruction.DiagonalBRTVNativeChainConeTargetInclusion31

/-! Both left reads of the actual joint cone on the original B stalk.
Use the verified target inclusion and this literal inl into B × J',
before any localization or geometric triangle comparison. -/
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

abbrev literalOrdinaryStalkConeTargetInclusion21 {A B : Coh R}
    (f : A.M →ₗ[R] B.M) : object B ⟶ ordinaryStalkCone31 f :=
  actualNativeChainConeTargetInclusion31
    (show object A ⟶ object B from SYStalk.StalkComplex.morphism (M:=A) (N:=B) f)

def literalFixedStableRowsJointBIn21 :
    object (s.entryCok T.down) ⟶ literalJointRelationStalkCone21 s J' S' top g :=
  (show object (s.entryCok T.down) ⟶ object (literalSuppliedJointCoh21 (s.entryCok T.down) J') from
    literalJointCohStalkHeadIn21 (s.entryCok T.down) J') ≫
      literalOrdinaryStalkConeTargetInclusion21 (A:=s.entryCok Q.down)
        (B:=literalSuppliedJointCoh21 (s.entryCok T.down) J') (Slice.topPushoutRelation21 top g)

private theorem literalFixedStableRowsLeftChain_ext21 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  have he : f.app = g.app := funext (fun n => LinearMap.ext (h n))
  cases f
  cases g
  cases he
  rfl

theorem literalFixedStableRowsJointBIn_toPlain21 :
    literalFixedStableRowsJointBIn21 s J' S' top g ≫
        literalJointStalkConeCompare21 s J' S' top g =
      literalOrdinaryStalkConeTargetInclusion21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g := by
  let A := s.entryCok Q.down
  let B := s.entryCok T.down
  let E := literalJointRelationStalkCone21 s J' S' top g
  let C := ordinaryStalkCone31 (M:=A) (N:=B) g
  let j : Chain (object B).cochain E.cochain := literalFixedStableRowsJointBIn21 s J' S' top g
  let u : Chain E.cochain C.cochain := literalJointStalkConeCompare21 s J' S' top g
  let i : Chain (object B).cochain C.cochain := literalOrdinaryStalkConeTargetInclusion21 (A:=A) (B:=B) g
  change Chain.comp u j = i
  apply literalFixedStableRowsLeftChain_ext21
  intro n y
  apply Prod.ext
  · change (literalJointCohStalkFirst21 B J').app n
      ((literalJointCohStalkHeadIn21 B J').app n y) = y
    exact literalJointCohStalkFirst_headIn21 B J' n y
  · change -(0 : (object A).cochain.X (n+1)) = 0
    exact neg_zero

theorem literalFixedStableRowsJointBIn_toW21 :
    literalFixedStableRowsJointBIn21 s J' S' top g ≫
        literalFixedStableRowsJointToW21 s J' W S' top bot g b' hl hr =
      (show object (s.entryCok T.down) ⟶ object W from
        SYStalk.StalkComplex.morphism (M:=s.entryCok T.down) (N:=W) bot.i) := by
  let B := s.entryCok T.down
  let E := literalJointRelationStalkCone21 s J' S' top g
  let j : Chain (object B).cochain E.cochain := literalFixedStableRowsJointBIn21 s J' S' top g
  let π : Chain E.cochain (object W).cochain :=
    literalFixedStableRowsJointToW21 s J' W S' top bot g b' hl hr
  let i : Chain (object B).cochain (object W).cochain :=
    SYStalk.StalkComplex.morphism (M:=B) (N:=W) bot.i
  change Chain.comp π j = i
  apply literalFixedStableRowsLeftChain_ext21
  intro n y
  by_cases hn : n = 0
  · subst n
    change bot.i y + b' 0 = bot.i y
    rw [map_zero, add_zero]
  · exact @Subsingleton.elim ((SYStalk.StalkComplex.single W).X n)
      (SYStalk.StalkComplex.nonzero_degree_trivial W n hn) _ _

#print axioms literalOrdinaryStalkConeTargetInclusion21
#print axioms literalFixedStableRowsJointBIn21
#print axioms literalFixedStableRowsJointBIn_toPlain21
#print axioms literalFixedStableRowsJointBIn_toW21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
