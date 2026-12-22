import HigherReconstruction.HRMarkedGeneralCupCochainLinearity
import HigherReconstruction.HRMarkedGeneralCupFrontFull
import HigherReconstruction.HRMarkedGeneralCupRearFull
import HigherReconstruction.HRMarkedGeneralCupSharedOuterFull
import HigherReconstruction.HRMarkedGeneralCupUnaryFull
import HigherReconstruction.HRMarkedGeneralCupMergeFull

/-!
# Leibniz for the full original input differential rhs

The original four terms are front, unary, adjacent merge, and rear.
The two otherwise extra internal outer terms cancel on the exact
same scan. No single-object replacement or comparison is used.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x z : S} {r s n : ℤ}
set_option maxHeartbeats 3600000
set_option maxRecDepth 7700

def auditCupRhs (f : TermsAt L r) : TermsAt L (r+1) :=
  fun {_ _ n'} w h => rhs f w (n:=n') (by omega)

def auditCupRhsFaces (f : TermsAt L r) : TermsAt L (r+1) :=
  @auditCupCochainCombine k ‹Field k› S L (r+1) AuditCupCochainOp.plus
    (auditCupFront (k:=k) (L:=L) f)
    (auditCupCochainCombine (k:=k) (L:=L) (r:=r+1) .plus
      (auditCupCochainCombine (k:=k) (L:=L) (r:=r+1) .plus
        (auditCupInputFace .unary f) (auditCupInputFace .merge f))
      (auditCupRear (k:=k) (L:=L) f))

theorem audit_cup_rhs_decompose (f : TermsAt L r) :
    (auditCupRhs (k:=k) (L:=L) f : TermsAt L (r+1)) =
      (auditCupRhsFaces (k:=k) (L:=L) f : TermsAt L (r+1)) := by
  funext a b n' w h
  unfold auditCupRhs auditCupRhsFaces auditCupCochainCombine AuditCupCochainOp.eval
  exact audit_rhs_real_face_partition (k:=k) (L:=L) f w (n:=n') (by omega)

theorem audit_general_walk_cup_rhs (f : TermsAt L r) (g : TermsAt L s)
    (w : Walk L x z) (h : w.deg+(r+s)+1=n) :
    rhs (auditWalkCup (k:=k) (L:=L) f g) w (n:=n) h =
      auditWalkCup (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupRhs (k:=k) (L:=L) f) g w
        (n:=n) (by omega) +
      twist r (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupRhs (k:=k) (L:=L) g) w
        (n:=n) (by omega)) := by
  have h₀ : w.deg+((r+s)+1)=n := by omega
  let C : TermsAt L (r+s) := auditWalkCup (k:=k) (L:=L) f g
  have H : rhs C w (n:=n) h =
      front C w (n:=n) h + (auditCupInputFace .unary C w (n:=n) h₀ +
        auditCupInputFace .merge C w (n:=n) h₀ + auditCupRear (k:=k) (L:=L) C w (n:=n) h₀) :=
    audit_rhs_real_face_partition (k:=k) (L:=L) C w h
  rw [H, audit_general_walk_cup_front (k:=k) (L:=L) f g w h,
    audit_general_walk_cup_unary_face (k:=k) (L:=L) f g w h,
    audit_general_walk_cup_merge_face (k:=k) (L:=L) f g w h,
    audit_general_walk_cup_rear (k:=k) (L:=L) f g w h₀,
    audit_cup_rhs_decompose (k:=k) (L:=L) f,
    audit_cup_rhs_decompose (k:=k) (L:=L) g]
  simp only [auditCupRhsFaces, audit_walk_cup_cochain_combine_left,
    audit_walk_cup_cochain_combine_right, AuditCupCochainOp.eval, audit_cup_twist_add]
  let A := auditWalkCup (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupRear (k:=k) (L:=L) f) g w
    (n:=n) (by omega)
  let B := twist r (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupFront (k:=k) (L:=L) g)
    w (n:=n) (by omega))
  have hAB : A+B=0 := audit_general_walk_cup_shared_outer_cancel (k:=k) (L:=L) f g w h
  have hA : A = -B := by
    calc
      A = (A+B)-B := by abel
      _ = -B := by rw [hAB,zero_sub]
  rw [show auditWalkCup (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupRear (k:=k) (L:=L) f) g w
      (n:=n) (by omega) = -B from hA]
  dsimp only [B]
  abel

#print axioms audit_cup_rhs_decompose
#print axioms audit_general_walk_cup_rhs
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
