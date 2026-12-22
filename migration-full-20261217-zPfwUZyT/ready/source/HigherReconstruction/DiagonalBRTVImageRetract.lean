import HigherReconstruction.DiagonalBRTVDetection
import HigherReconstruction.DiagonalBRTVAdmitRoute
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace Table
variable {J : Type w} {L : Table.{u,v,w} k J} {M : Table.{u,v,w} k S}
    {X Y Z T : S}
open ConeTransport

theorem GrSplit.of_shift (a : M.GrSplit X Y n) (h : M.Shift Z Y n) : M.Split X Z := by
  obtain ⟨i,p,hi⟩ := a
  obtain ⟨b,c,_,e⟩ := h
  refine ⟨M.comp (neg_add_cancel n) c i,M.comp (neg_add_cancel n) p b,?_⟩
  rw [M.reassocH (neg_add_cancel n) (zero_add 0) (add_zero n) (neg_add_cancel n),
    ← M.reassocH (add_neg_cancel n) (zero_add n) (neg_add_cancel n) (add_zero n),
    e,(unitH _).1,hi]

namespace Embedding
variable (F : L.Embedding M)

def image (X : S) : Prop := ∃ x, Nonempty (M.Match (F.obj x) X)

theorem of_split (h : Karoubi.closed L) (x : J) (e : M.Split X (F.obj x)) :
    F.image X := by
  obtain ⟨i,p,hi⟩ := e
  obtain ⟨y,j,q,hj,eq⟩ := Karoubi.split_lift F h x _ (Karoubi.idem i p hi)
  exact ⟨y,Karoubi.unique j q i p hj hi eq⟩

theorem of_gr (h : Karoubi.closed L) (s : L.Shifts)
    (e : M.GrSplit X Y n) (y : F.image Y) : F.image X := by
  obtain ⟨u,⟨m⟩⟩ := y
  let C := Category.mk S M
  let r := Route.identityLeg C
  have g : M.GrSplit X (F.obj u) n :=
    (r.graded (x:=X) (a:=X) (y:=Y) (b:=F.obj u)
      ⟨Match.refl M X⟩ ⟨m.rev⟩ n).mp e
  obtain ⟨v,hv⟩ := s u n
  exact F.of_split h v (g.of_shift ((F.arrow.shift u v n).mp hv))

#print axioms GrSplit.of_shift
#print axioms of_gr
end Embedding
end Table
end HigherReconstruction.PointRecovery.Morita
end
