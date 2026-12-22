import HigherReconstruction.HRMarkedWalkCupTransport

/-!
# The output differential of an actual multi-object cup cut

The product is the original Table.m at the original two endpoints.
The second Leibniz sign is the ordinary degree of the first cochain,
because s|v| + (|v|+r) = r+(s+1)|v|. This is the output differential,
not yet the full Hochschild differential with its input faces.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights DiagonalRight
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z : S} {r s n : ℤ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200

def auditCupOutputDiff (f : TermsAt L r) : TermsAt L (r+1) :=
  fun {x y n} w e =>
    (show (w.deg+r)+1=n by omega) ▸ ((L.hom x y).d (w.deg+r) (f w rfl))

theorem audit_cup_output_diff_at (f : TermsAt L r) (w : Walk L x y)
    (h : w.deg+r=n) :
    auditCupOutputDiff (k:=k) (L:=L) (r:=r) f w (n:=n+1) (by omega) =
      (L.hom x y).d n (f w h) := by
  subst n
  rfl

theorem audit_cup_twist_add {M : Type*} [AddCommGroup M] (p : ℤ) (x y : M) :
    twist p (x+y) = twist p x + twist p y := by
  unfold twist
  split <;> simp

private theorem outputCupPieceAt (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) {i j : ℤ}
    (ha : v.deg+r=i) (hb : w.deg+s=j) (hc : i+j=n)
    (h : v.deg+w.deg+(r+s)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v w h =
      twist (s*v.deg) (L.m hc (f v ha) (g w hb)) := by
  subst i
  subst j
  rfl

theorem audit_cup_piece_output_diff (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) (h : v.deg+w.deg+(r+s)=n) :
    (L.hom x z).d n (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v w h) =
      auditCupPiece (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupOutputDiff (k:=k) (L:=L) (r:=r) f) g v w
        (n:=n+1) (by omega) +
      twist r (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupOutputDiff (k:=k) (L:=L) (r:=s) g) v w
        (n:=n+1) (by omega)) := by
  let a := f v (n:=v.deg+r) rfl
  let b := g w (n:=w.deg+s) rfl
  have e : (v.deg+r)+(w.deg+s)=n := by omega
  have eL : ((v.deg+r)+1)+(w.deg+s)=n+1 := by omega
  have eR : (v.deg+r)+((w.deg+s)+1)=n+1 := by omega
  have hL : v.deg+w.deg+(r+1+s)=n+1 := by omega
  have hR : v.deg+w.deg+(r+(s+1))=n+1 := by omega
  have hdL : auditCupPiece (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupOutputDiff (k:=k) (L:=L) (r:=r) f) g v w hL =
      twist (s*v.deg) (L.m eL ((L.hom y z).d (v.deg+r) a) b) :=
    (outputCupPieceAt (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupOutputDiff (k:=k) (L:=L) (r:=r) f) g v w
      (by omega) rfl eL hL).trans
      (congrArg (fun t => twist (s*v.deg) (L.m eL t b))
        (audit_cup_output_diff_at (k:=k) (L:=L) (r:=r) f v (n:=v.deg+r) rfl))
  have hdR : auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupOutputDiff (k:=k) (L:=L) (r:=s) g) v w hR =
      twist ((s+1)*v.deg) (L.m eR a ((L.hom x y).d (w.deg+s) b)) :=
    (outputCupPieceAt (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupOutputDiff (k:=k) (L:=L) (r:=s) g) v w
      rfl (by omega) eR hR).trans
      (congrArg (fun t => twist ((s+1)*v.deg) (L.m eR a t))
        (audit_cup_output_diff_at (k:=k) (L:=L) (r:=s) g w (n:=w.deg+s) rfl))
  rw [hdL,hdR]
  change (L.hom x z).d n (twist (s*v.deg) (L.m e a b)) = _
  rw [twist_map,L.leibniz e a b,audit_cup_twist_add]
  apply congrArg (_ + ·)
  rw [← twist_sum,← twist_sum,show s*v.deg+(v.deg+r)=r+(s+1)*v.deg by ring]

#print axioms audit_cup_output_diff_at
#print axioms audit_cup_twist_add
#print axioms audit_cup_piece_output_diff
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
