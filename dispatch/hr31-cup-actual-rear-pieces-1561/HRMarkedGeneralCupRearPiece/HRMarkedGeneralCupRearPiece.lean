import HigherReconstruction.HRMarkedWalkCupTransport

/-!
# The real final outer cup face at each non-final cut

The last arrow remains in the second factor. Apply its original
finalFace there, then use associativity of the same Table
multiplication. The sign includes the fixed first prefix and
is exactly the sign of the final face on the unsplit cup cut.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights DiagonalRight
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S} {p r s n : ℤ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200

private theorem rearCupPieceAt (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) {i j : ℤ}
    (ea : v.deg+r=i) (eb : w.deg+s=j) (ec : i+j=n)
    (h : v.deg+w.deg+(r+s)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v w h =
      twist (s*v.deg) (L.m ec (f v ea) (g w eb)) := by
  subst i
  subst j
  rfl

private theorem rearCupTwistNeg {G : Type*} [AddCommGroup G] (i : ℤ) (a : G) :
    twist i (-a) = -twist i a := by
  unfold twist
  split <;> rfl

theorem audit_general_cup_rear_piece (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (u : Walk L d y) (a : (L.hom x d).X p)
    (_h : (v.deg+u.deg)+(p-1)+(r+s)+1=n) :
    -twist (v.deg+u.deg+(r+s))
      (L.m (show (v.deg+u.deg+(r+s))+p=n by omega)
        (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v u rfl) a) =
      twist r (twist ((s+1)*v.deg)
        (L.m (show (v.deg+r)+((u.deg+s)+p)=n by omega) (f v rfl)
          (finalFace g u a (n:=(u.deg+s)+p) (by omega)))) := by
  let F := f v (n:=v.deg+r) rfl
  let G := g u (n:=u.deg+s) rfl
  let m := v.deg+u.deg+(r+s)
  have e : (v.deg+r)+(u.deg+s)=m := by dsimp [m]; omega
  have el : m+p=n := by dsimp [m]; omega
  have er : (v.deg+r)+((u.deg+s)+p)=n := by omega
  have hface :
      finalFace g u a (n:=(u.deg+s)+p) (by omega) =
        -twist (u.deg+s) (L.m rfl G a) := rfl
  rw [rearCupPieceAt (k:=k) (L:=L) (r:=r) (s:=s) f g v u rfl rfl e rfl,hface]
  have HL : L.m el (twist (s*v.deg) (L.m e F G)) a =
      twist (s*v.deg) (L.m el (L.m e F G) a) :=
    twist_map ((L.m el).flip a) _ _
  have HR : L.m er F (twist (u.deg+s) (L.m rfl G a)) =
      twist (u.deg+s) (L.m er F (L.m rfl G a)) :=
    twist_map (L.m er F) _ _
  have H : L.m el (L.m e F G) a = L.m er F (L.m rfl G a) :=
    L.assoc e el F G a
  change -twist m (L.m el (twist (s*v.deg) (L.m e F G)) a) =
    twist r (twist ((s+1)*v.deg) (L.m er F (-(twist (u.deg+s) (L.m rfl G a)))))
  rw [HL,map_neg,rearCupTwistNeg,rearCupTwistNeg,HR,
    ← twist_sum,← twist_sum,← twist_sum,H]
  rw [show m+s*v.deg=r+(s+1)*v.deg+(u.deg+s) by dsimp [m]; ring]

#print axioms audit_general_cup_rear_piece
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
