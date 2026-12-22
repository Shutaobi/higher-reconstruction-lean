import HigherReconstruction.DiagonalBRTVLiteralStalkConeSameSourceMiddleMap21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsNativeRoof21

/-! Change only the auxiliary middle J along a specified u on the same g.
This acts by (id_B × u, id_A[1]) on the exact (-g,j) relation cone.
Both U roofs still use the *same* negative source block. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain)

universe u
variable {R : Type u} [CommRing R]
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalJointCohFixedHeadMiddleMap21 (B J J' : Coh R) (v : J.M →ₗ[R] J'.M) :
    (literalSuppliedJointCoh21 B J).M →ₗ[R] (literalSuppliedJointCoh21 B J').M :=
  (LinearMap.fst R B.M J.M).prod (v.comp (LinearMap.snd R B.M J.M))

variable {k I : Type u} [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J J' S S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J.M S.M)
variable (top' : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
variable (v : J.M →ₗ[R] J'.M) (hv : ∀ x, v (top.i x) = top'.i x)

include hv in
def literalJointConeFixedHeadMiddleMap21 :
    literalJointRelationStalkCone21 s J S top g ⟶
      literalJointRelationStalkCone21 s J' S' top' g :=
  literalStalkConeSameSourceMiddleMap21
    (A:=s.entryCok Q.down)
    (B:=literalSuppliedJointCoh21 (s.entryCok T.down) J)
    (B':=literalSuppliedJointCoh21 (s.entryCok T.down) J')
    (Slice.topPushoutRelation21 top g) (Slice.topPushoutRelation21 top' g)
    (literalJointCohFixedHeadMiddleMap21 (s.entryCok T.down) J J' v)
    (fun x => Prod.ext rfl (hv x))

private theorem literalJointFixedHeadChain_ext21 {X Y : DiagonalTower.Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  have he : f.app = g.app := funext (fun n => LinearMap.ext (h n))
  cases f
  cases g
  cases he
  rfl

theorem literalJointConeFixedHeadMiddleMap_roof21 :
    literalJointConeFixedHeadMiddleMap21 s J J' S S' top top' g v hv ≫
      literalJointStalkConeCompare21 s J' S' top' g =
      literalJointStalkConeCompare21 s J S top g := by
  let B := s.entryCok T.down
  let A := s.entryCok Q.down
  let E : BoundedCoh R := literalJointRelationStalkCone21 s J S top g
  let E' : BoundedCoh R := literalJointRelationStalkCone21 s J' S' top' g
  let C : BoundedCoh R := ordinaryStalkCone31 (M:=A) (N:=B) g
  let K : Chain E.cochain E'.cochain :=
    literalJointConeFixedHeadMiddleMap21 s J J' S S' top top' g v hv
  let U' : Chain E'.cochain C.cochain := literalJointStalkConeCompare21 s J' S' top' g
  let U : Chain E.cochain C.cochain := literalJointStalkConeCompare21 s J S top g
  let c : Chain (object (literalSuppliedJointCoh21 B J)).cochain
      (object (literalSuppliedJointCoh21 B J')).cochain :=
    SYStalk.StalkComplex.morphism (M:=literalSuppliedJointCoh21 B J)
      (N:=literalSuppliedJointCoh21 B J') (literalJointCohFixedHeadMiddleMap21 B J J' v)
  let p := literalJointCohStalkFirst21 B J
  let p' := literalJointCohStalkFirst21 B J'
  change Chain.comp U' K = U
  apply literalJointFixedHeadChain_ext21
  intro n y
  rcases y with ⟨b,a⟩
  change U'.app n (K.app n (b,a)) = U.app n (b,a)
  have hk : K.app n (b,a) = (c.app n b,a) := rfl
  have hu' : U'.app n (c.app n b,a) = (p'.app n (c.app n b),-a) := rfl
  have hu : U.app n (b,a) = (p.app n b,-a) := rfl
  rw [hk,hu',hu]
  have hp : p'.app n (c.app n b) = p.app n b := by
    by_cases hn : n = 0
    · subst n
      rfl
    · exact @Subsingleton.elim ((object B).cochain.X n)
        (SYStalk.StalkComplex.nonzero_degree_trivial B n hn) _ _
  exact Prod.ext hp rfl

#print axioms literalJointCohFixedHeadMiddleMap21
#print axioms literalJointConeFixedHeadMiddleMap21
#print axioms literalJointConeFixedHeadMiddleMap_roof21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
