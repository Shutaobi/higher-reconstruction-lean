import HigherReconstruction.HRMarkedGeneralCupInputSigns

/-!
# The actual binary merge in one factor of an original multi-object cup cut

The two adjacent arrows are composed with the original Table.m.
Only cuts with both arrows in the same factor exist after merging.
The suspended degree in that factor rises by one, and the unchanged
other factor retains its original actual value.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d m o : S} {p q r s n : ℤ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

private theorem mergePieceAt (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) {i j : ℤ}
    (ea : v.deg+r=i) (eb : w.deg+s=j) (ec : i+j=n)
    (h : v.deg+w.deg+(r+s)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v w h =
      twist (s*v.deg) (L.m ec (f v ea) (g w eb)) := by
  subst i
  subst j
  rfl

theorem audit_general_cup_merge_left_piece (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom d y).X p) (b : (L.hom o d).X q)
    (u : Walk L m o) (w : Walk L x m)
    (_h : (v.deg+(p-1+(q-1+u.deg)))+w.deg+(r+s)+1=n) :
    twist (v.deg+(r+s)+(p-1))
      (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g
        (v.append (.cons (L.m (rfl : p+q=p+q) a b) u)) w (n:=n)
        (by rw [deg_append,deg_cons]; omega)) =
      twist (s*(v.deg+(p-1+(q-1+u.deg))))
        (L.m (show (v.deg+(p-1+(q-1+u.deg))+r+1)+(w.deg+s)=n by omega)
          (collapse f v a b u (n:=v.deg+(p-1+(q-1+u.deg))+r+1) rfl) (g w rfl)) := by
  let dV := v.append (.cons (L.m (rfl : p+q=p+q) a b) u)
  let ell := v.deg+(p-1+(q-1+u.deg))
  let i := ell+r+1
  have ev : dV.deg=ell+1 := by
    change (v.append (.cons (L.m (rfl : p+q=p+q) a b) u)).deg=v.deg+(p-1+(q-1+u.deg))+1
    rw [deg_append,deg_cons]
    omega
  have ef : dV.deg+r=i := by dsimp [i]; omega
  have e : i+(w.deg+s)=n := by dsimp [i,ell]; omega
  let F := f dV (n:=i) ef
  let G := g w (n:=w.deg+s) rfl
  have ep : dV.deg+w.deg+(r+s)=n := by dsimp [ell] at ev; omega
  have H : auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g dV w ep =
      twist (s*(ell+1)) (L.m e F G) :=
    (mergePieceAt (k:=k) (L:=L) (r:=r) (s:=s) f g dV w ef rfl e ep).trans
      (congrArg (fun j => twist (s*j) (L.m e F G)) ev)
  have HA : collapse f v a b u (n:=i) rfl = twist (v.deg+r+(p-1)) F := rfl
  change twist (v.deg+(r+s)+(p-1)) (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g dV w ep) =
    twist (s*ell) (L.m e (collapse f v a b u (n:=i) rfl) G)
  rw [H,HA,show v.deg+(r+s)+(p-1)=(v.deg+(p-1))+(r+s) by omega,
    show v.deg+r+(p-1)=(v.deg+(p-1))+r by omega]
  exact audit_general_cup_left_input_sign e F G r s (v.deg+(p-1)) ell

theorem audit_general_cup_merge_right_piece (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L m z) (u : Walk L y m) (a : (L.hom d y).X p)
    (b : (L.hom o d).X q) (w : Walk L x o)
    (_h : v.deg+(u.deg+(p-1+(q-1+w.deg)))+(r+s)+1=n) :
    twist (v.deg+u.deg+(r+s)+(p-1))
      (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v
        (u.append (.cons (L.m (rfl : p+q=p+q) a b) w)) (n:=n)
        (by rw [deg_append,deg_cons]; omega)) =
      twist r (twist ((s+1)*v.deg)
        (L.m (show (v.deg+r)+(u.deg+(p-1+(q-1+w.deg))+s+1)=n by omega) (f v rfl)
          (collapse g u a b w (n:=u.deg+(p-1+(q-1+w.deg))+s+1) rfl))) := by
  let dW := u.append (.cons (L.m (rfl : p+q=p+q) a b) w)
  let j := u.deg+(p-1+(q-1+w.deg))+s+1
  have ew : dW.deg=u.deg+(p-1+(q-1+w.deg))+1 := by
    change (u.append (.cons (L.m (rfl : p+q=p+q) a b) w)).deg=u.deg+(p-1+(q-1+w.deg))+1
    rw [deg_append,deg_cons]
    omega
  have eg : dW.deg+s=j := by dsimp [j]; omega
  have e : (v.deg+r)+j=n := by dsimp [j]; omega
  let F := f v (n:=v.deg+r) rfl
  let G := g dW (n:=j) eg
  have ep : v.deg+dW.deg+(r+s)=n := by omega
  have H : auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v dW ep =
      twist (s*v.deg) (L.m e F G) :=
    mergePieceAt (k:=k) (L:=L) (r:=r) (s:=s) f g v dW rfl eg e ep
  have HA : collapse g u a b w (n:=j) rfl = twist (u.deg+s+(p-1)) G := rfl
  change twist (v.deg+u.deg+(r+s)+(p-1)) (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v dW ep) =
    twist r (twist ((s+1)*v.deg) (L.m e F (collapse g u a b w (n:=j) rfl)))
  rw [H,HA,show v.deg+u.deg+(r+s)+(p-1)=v.deg+(u.deg+(p-1))+(r+s) by omega,
    show u.deg+s+(p-1)=(u.deg+(p-1))+s by omega]
  exact audit_general_cup_right_input_sign e F G r s (u.deg+(p-1)) v.deg

#print axioms audit_general_cup_merge_left_piece
#print axioms audit_general_cup_merge_right_piece
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
