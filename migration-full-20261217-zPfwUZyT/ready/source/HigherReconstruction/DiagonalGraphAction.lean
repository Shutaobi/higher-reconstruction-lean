import HigherReconstruction.DiagonalGraphSquare
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}


namespace Hoch
universe r s t
variable {T : Type s} {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T}


namespace Square
universe d
variable {F : L.Embedding M}
    {A : Reading.{u,v,w,r} L} {B : Reading.{u,v,s,t} M}
    (Q : Square.{u,v,w,r,s,t,d} F A B)

/-- The two output classes act compatibly on each named object.
Proof: evaluate the glued representative on the mixed identity. -/
theorem on_class (x : Q.middle.groups.X (-1)) (a : S) :
    F.mapH a a ((A.act (Q.l.run (-1) x)).val a) =
      (B.act (Q.r.run (-1) x)).val (F.obj a) := by
  obtain ⟨z,rfl⟩ := Q.middle.onto x
  rw [Q.toL,Q.toR,A.value,B.value,Q.literalL,Q.literalR]
  exact Table.Graph.seam_class F (Q.middle.jet z) a

/-- Exactly i_A^* ∘ (i_B^*)⁻¹. The hypothesis is Keller's
quasi-isomorphism on the B-side, not a hypothesis on the action. -/
def pull (q : Q.r.Bij) : Transfer B.groups A.groups :=
  (Q.r.inv q).thenMap Q.l

theorem pull_bij (q : Q.r.Bij) (p : Q.l.Bij) : (Q.pull q).Bij :=
  Transfer.bij_comp (Q.r.inv_bij q) p

theorem on_pull (q : Q.r.Bij) (x : B.groups.X (-1)) (a : S) :
    F.mapH a a ((A.act ((Q.pull q).run (-1) x)).val a) = (B.act x).val (F.obj a) := by
  have e := Q.on_class ((Q.r.inv q).run (-1) x) a
  rw [Q.r.after_inv] at e
  exact e

theorem center (q : Q.r.Bij) (x : B.groups.X (-1)) :
    A.act ((Q.pull q).run (-1) x) = F.restrictCenter (B.act x) := by
  apply Table.Center.ext
  intro i
  apply (F.mapH i i).injective
  rw [Q.on_pull,F.on_image]

#print axioms on_class
#print axioms pull
#print axioms center
end Square
end Hoch
end HigherReconstruction.PointRecovery.Morita
end
