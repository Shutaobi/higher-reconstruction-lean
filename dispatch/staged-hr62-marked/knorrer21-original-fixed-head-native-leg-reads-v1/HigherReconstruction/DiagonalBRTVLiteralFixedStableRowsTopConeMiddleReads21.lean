import HigherReconstruction.DiagonalBRTVLiteralStalkConeSameSourceMiddleMap21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsTopConnectingQAc21

/-! The same-source map on the two actual top cones. Read the prescribed
quotient alpha and the literally unchanged shift projection. These are
native chain equalities, independent of projectivity or localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain Cochain)

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q : Z2.Label F}
variable (J J' S S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J.M S.M)
variable (top' : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (v : J.M →ₗ[R] J'.M) (hv : ∀ x, v (top.i x) = top'.i x)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

include hv in
def literalFixedStableRowsTopConeMiddleMap21 :
    ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J) top.i ⟶
      ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J') top'.i :=
  literalStalkConeSameSourceMiddleMap21 (A:=s.entryCok Q.down) (B:=J) (B':=J')
    top.i top'.i v hv

private theorem literalFixedHeadTopChain_ext21 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  have he : f.app = g.app := funext (fun n => LinearMap.ext (h n))
  cases f
  cases g
  cases he
  rfl

theorem literalFixedStableRowsTopConeMiddle_quotient21
    (α : S.M →ₗ[R] S'.M) (hα : ∀ z, α (top.p z) = top'.p (v z)) :
    literalFixedStableRowsTopConeMiddleMap21 s J J' S S' top top' v hv ≫
      literalFixedStableRowsTopStalkProjection21 s J' S' top' =
    literalFixedStableRowsTopStalkProjection21 s J S top ≫
      (show object S ⟶ object S' from SYStalk.StalkComplex.morphism (M:=S) (N:=S') α) := by
  let A := s.entryCok Q.down
  let E : BoundedCoh R := ordinaryStalkCone31 (M:=A) (N:=J) top.i
  let E' : BoundedCoh R := ordinaryStalkCone31 (M:=A) (N:=J') top'.i
  let K : Chain E.cochain E'.cochain := literalFixedStableRowsTopConeMiddleMap21 s J J' S S' top top' v hv
  let ε : Chain E.cochain (object S).cochain := literalFixedStableRowsTopStalkProjection21 s J S top
  let ε' : Chain E'.cochain (object S').cochain := literalFixedStableRowsTopStalkProjection21 s J' S' top'
  let a : Chain (object S).cochain (object S').cochain := SYStalk.StalkComplex.morphism (M:=S) (N:=S') α
  change Chain.comp ε' K = Chain.comp a ε
  apply literalFixedHeadTopChain_ext21
  intro n x
  by_cases hn : n = 0
  · subst n
    rcases x with ⟨z,_⟩
    change top'.p (v z) = α (top.p z)
    exact (hα z).symm
  · exact @Subsingleton.elim ((object S').cochain.X n)
      (SYStalk.StalkComplex.nonzero_degree_trivial S' n hn) _ _

theorem literalFixedStableRowsTopConeMiddle_source21 :
    literalFixedStableRowsTopConeMiddleMap21 s J J' S S' top top' v hv ≫
      literalFixedStableRowsTopSourceProjection21 s J' S' top' =
    literalFixedStableRowsTopSourceProjection21 s J S top := by
  let A := s.entryCok Q.down
  let E : BoundedCoh R := ordinaryStalkCone31 (M:=A) (N:=J) top.i
  let E' : BoundedCoh R := ordinaryStalkCone31 (M:=A) (N:=J') top'.i
  let A₁ := nativeShift31 (object A) 1
  let K : Chain E.cochain E'.cochain := literalFixedStableRowsTopConeMiddleMap21 s J J' S S' top top' v hv
  let p : Chain E.cochain A₁.cochain := literalFixedStableRowsTopSourceProjection21 s J S top
  let p' : Chain E'.cochain A₁.cochain := literalFixedStableRowsTopSourceProjection21 s J' S' top'
  change Chain.comp p' K = p
  apply literalFixedHeadTopChain_ext21
  intro n z
  rcases z with ⟨_,_⟩
  rfl

#print axioms literalFixedStableRowsTopConeMiddleMap21
#print axioms literalFixedStableRowsTopConeMiddle_quotient21
#print axioms literalFixedStableRowsTopConeMiddle_source21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
