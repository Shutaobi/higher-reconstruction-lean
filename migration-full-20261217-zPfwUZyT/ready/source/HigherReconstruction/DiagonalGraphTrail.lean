import HigherReconstruction.DiagonalGraphAction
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


variable {C D E : Category.{u,v,w} k}
  {A : Reading.{u,v,w,r} C.dg} {B : Reading.{u,v,w,r} D.dg} {N : Reading.{u,v,w,r} E.dg}
  {f : Route C D} {g : Route D E}

/-- Store the actual Keller graph at every forward dg arrow in the
given zigzag. Both literal restrictions are invertible for a
quasi-equivalence. This is input only at the single-arrow level. -/
inductive Trail : {C D : Category.{u,v,w} k} → Route C D →
    Reading.{u,v,w,r} C.dg → Reading.{u,v,w,r} D.dg →
    Type (max u (v+1) (w+1) (r+1))
  | forward {C D} (F : QuasiEquivalence C D) {A B}
      (Q : Square.{u,v,w,r,w,r,r} F.toEmbedding A B)
      (q : Q.r.Bij) (p : Q.l.Bij) : Trail (Route.forward F) A B
  | symm {C D} {f : Route C D} {A B} :
      Trail f A B → Trail f.symm B A
  | trans {C D E} {f : Route C D} {g : Route D E} {A B N} :
      Trail f A B → Trail g B N → Trail (f.trans g) A N

structure Pass (f : Route C D) (A : Reading.{u,v,w,r} C.dg) (B : Reading.{u,v,w,r} D.dg) where
  op : Transfer B.groups A.groups
  bij : op.Bij
  center : ∀ x, A.act (op.run (-1) x) = f.center (B.act x)

namespace Pass

def forward (F : QuasiEquivalence C D) (Q : Square.{u,v,w,r,w,r,r} F.toEmbedding A B)
    (q : Q.r.Bij) (p : Q.l.Bij) : Pass (.forward F) A B :=
  ⟨Q.pull q,Q.pull_bij q p,Q.center q⟩

def symm (P : Pass f A B) : Pass f.symm B A where
  op := P.op.inv P.bij
  bij := P.op.inv_bij _
  center x := by
    apply f.center.injective
    change _ = f.center (f.center.symm _)
    rw [Equiv.apply_symm_apply,← P.center,P.op.after_inv]

def trans (P : Pass f A B) (R : Pass g B N) : Pass (f.trans g) A N where
  op := R.op.thenMap P.op
  bij := Transfer.bij_comp R.bij P.bij
  center x := (P.center _).trans (congrArg f.center (R.center x))

#print axioms forward
#print axioms symm
#print axioms trans
end Pass

def Trail.result (H : Trail f A B) : Pass f A B := by
  clear g N E
  induction H with
  | forward F Q q p => exact Pass.forward F Q q p
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

#print axioms Trail.result
end Hoch
end HigherReconstruction.PointRecovery.Morita
end
