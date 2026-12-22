import HigherReconstruction.HRMarkedWalkCupTransport

/-!
# The original first outer face in each nonempty cup prefix

The leftmost arrow is multiplied on the left before taking its
remaining prefix values. This is a true Table identity, with no
single-object reduction, and is the cut-level version of
front(f cup g) = front(f) cup g.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights DiagonalRight
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S} {p r s n : ℤ}
set_option maxHeartbeats 2100000
set_option maxRecDepth 6200

def auditCupFront (f : TermsAt L r) : TermsAt L (r+1) :=
  fun {_ _ n'} w h => front f w (n:=n') (by omega)

private theorem frontCupPieceAt (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) {i j : ℤ}
    (ha : v.deg+r=i) (hb : w.deg+s=j) (hc : i+j=n)
    (h : v.deg+w.deg+(r+s)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v w h =
      twist (s*v.deg) (L.m hc (f v ha) (g w hb)) := by
  subst i
  subst j
  rfl

private theorem frontCupAssoc {c : S} {p₁ p₂ p₃ i j : ℤ}
    (e₁ : p₁+p₂=i) (e₂ : i+p₃=n) (e₃ : p₂+p₃=j) (e₄ : p₁+j=n)
    (a : (L.hom d z).X p₁) (b : (L.hom y d).X p₂) (c₀ : (L.hom c y).X p₃) :
    L.m e₂ (L.m e₁ a b) c₀ = L.m e₄ a (L.m e₃ b c₀) := by
  subst i
  subst j
  exact L.assoc rfl e₂ a b c₀

theorem audit_general_cup_front_piece (f : TermsAt L r) (g : TermsAt L s)
    (a : (L.hom d z).X p) (v : Walk L y d) (w : Walk L x y)
    (h : (p-1+v.deg)+w.deg+(r+1+s)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupFront (k:=k) (L:=L) (r:=r) f)
      g (.cons a v) w h =
      twist ((r+s)*(p-1))
        (L.m (show p+(v.deg+w.deg+(r+s))=n by omega) a
          (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v w rfl)) := by
  let F := f v (n:=v.deg+r) rfl
  let G := g w (n:=w.deg+s) rfl
  have ei : (Walk.cons a v).deg+(r+1)=p+(v.deg+r) := by rw [deg_cons]; omega
  have el : (p+(v.deg+r))+(w.deg+s)=n := by omega
  have em : (v.deg+r)+(w.deg+s)=v.deg+w.deg+(r+s) := by omega
  have er : p+(v.deg+w.deg+(r+s))=n := by omega
  have hF : auditCupFront (k:=k) (L:=L) (r:=r) f (.cons a v) (n:=p+(v.deg+r)) ei =
      twist (r*(p-1)) (L.m rfl a F) := rfl
  rw [frontCupPieceAt (k:=k) (L:=L) (r:=r+1) (s:=s)
    (auditCupFront (k:=k) (L:=L) (r:=r) f) g (.cons a v) w ei rfl el h,hF,
    frontCupPieceAt (k:=k) (L:=L) (r:=r) (s:=s) f g v w rfl rfl em rfl]
  change twist (s*(Walk.cons a v).deg) (L.m el (twist (r*(p-1)) (L.m rfl a F)) G) =
    twist ((r+s)*(p-1)) (L.m er a (twist (s*v.deg) (L.m em F G)))
  have HL : L.m el (twist (r*(p-1)) (L.m rfl a F)) G =
      twist (r*(p-1)) (L.m el (L.m rfl a F) G) :=
    twist_map ((L.m el).flip G) _ _
  have HR : L.m er a (twist (s*v.deg) (L.m em F G)) =
      twist (s*v.deg) (L.m er a (L.m em F G)) :=
    twist_map (L.m er a) _ _
  have HM : L.m el (L.m rfl a F) G = L.m er a (L.m em F G) :=
    frontCupAssoc (L:=L) rfl el em er a F G
  rw [deg_cons,HL,HR,← twist_sum,← twist_sum,HM,
    show s*(p-1+v.deg)+r*(p-1)=(r+s)*(p-1)+s*v.deg by ring]

#print axioms audit_general_cup_front_piece
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
