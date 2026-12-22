import HigherReconstruction.DiagonalBRTVLiteralSuppliedJointStalkConeToW21

/-! First raw comparison for the original supplied pushout:
Cone(-g,j') → Cone(g), given by (pr_B,-id) on the native
cone coordinates. The original product Coh and top relation
are unchanged. This is a chain map, not yet a perfect denominator. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain)

universe u
variable {R : Type u} [CommRing R]

def literalJointCohStalkFirst21 (B J : Coh R) :
    Chain (object (literalSuppliedJointCoh21 B J)).cochain (object B).cochain :=
  SYStalk.StalkComplex.morphism (M:=literalSuppliedJointCoh21 B J) (N:=B)
    (LinearMap.fst R B.M J.M)

variable {k I : Type u} [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalJointCohStalkFirst_relation21 (i : ℤ)
    (x : (object (s.entryCok Q.down)).cochain.X i) :
    (literalJointCohStalkFirst21 (s.entryCok T.down) J').app i
      ((SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down)
        (N:=literalSuppliedJointCoh21 (s.entryCok T.down) J') (Slice.topPushoutRelation21 top g)).app i x)
    = -((SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g).app i x) := by
  by_cases hi : i = 0
  · subst i
    rfl
  · letI : Subsingleton ((object (s.entryCok T.down)).cochain.X i) :=
      SYStalk.StalkComplex.nonzero_degree_trivial (s.entryCok T.down) i hi
    exact Subsingleton.elim _ _

abbrev literalJointRelationStalkCone21 : BoundedCoh R :=
  ordinaryStalkCone31 (M:=s.entryCok Q.down)
    (N:=literalSuppliedJointCoh21 (s.entryCok T.down) J') (Slice.topPushoutRelation21 top g)

def literalJointStalkConeCompare21 :
    literalJointRelationStalkCone21 s J' S' top g ⟶
      ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g := by
  let A := s.entryCok Q.down
  let B := s.entryCok T.down
  let M := literalSuppliedJointCoh21 B J'
  let G : Chain (object A).cochain (object B).cochain :=
    SYStalk.StalkComplex.morphism (M:=A) (N:=B) g
  let Rj : Chain (object A).cochain (object M).cochain :=
    SYStalk.StalkComplex.morphism (M:=A) (N:=M) (Slice.topPushoutRelation21 top g)
  let p := literalJointCohStalkFirst21 B J'
  exact (show Chain (literalJointRelationStalkCone21 s J' S' top g).cochain
      (ordinaryStalkCone31 (M:=A) (N:=B) g).cochain from {
    app i := ((p.app i).comp
      (LinearMap.fst R ((object M).cochain.X i) ((object A).cochain.X (i+1)))).prod
      (-(LinearMap.snd R ((object M).cochain.X i) ((object A).cochain.X (i+1))))
    comm i := by
      rintro ⟨b,x⟩
      change ((object B).cochain.d i (p.app i b) + G.app (i+1) (-x),
        -(object A).cochain.d (i+1) (-x)) =
        (p.app (i+1) ((object M).cochain.d i b + Rj.app (i+1) x),
          -(-(object A).cochain.d (i+1) x))
      apply Prod.ext
      · change (object B).cochain.d i (p.app i b) + G.app (i+1) (-x) =
          p.app (i+1) ((object M).cochain.d i b + Rj.app (i+1) x)
        have h : p.app (i+1) (Rj.app (i+1) x) = -(G.app (i+1) x) :=
          literalJointCohStalkFirst_relation21 s J' S' top g (i+1) x
        rw [p.comm i b, map_neg (G.app (i+1)), map_add (p.app (i+1)), h]
      · change -(object A).cochain.d (i+1) (-x) = -(-(object A).cochain.d (i+1) x)
        rw [map_neg] })

theorem literalJointStalkConeCompare_app21 (i : ℤ)
    (b : (object (literalSuppliedJointCoh21 (s.entryCok T.down) J')).cochain.X i)
    (x : (object (s.entryCok Q.down)).cochain.X (i+1)) :
    (show Chain (literalJointRelationStalkCone21 s J' S' top g).cochain
      (ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g).cochain from
        literalJointStalkConeCompare21 s J' S' top g).app i (b,x) =
      ((literalJointCohStalkFirst21 (s.entryCok T.down) J').app i b,-x) := rfl

#print axioms literalJointCohStalkFirst21
#print axioms literalJointCohStalkFirst_relation21
#print axioms literalJointRelationStalkCone21
#print axioms literalJointStalkConeCompare21
#print axioms literalJointStalkConeCompare_app21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
