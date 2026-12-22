import HigherReconstruction.HRMarkedWalkCupTransport

/-!
# Cancellation of the two true outer faces at one internal cup cut

For the same composable walk v · a · w, the final face of the first
factor at the cut after a cancels the front face of the second factor
at the cut before a. The signs agree by
s(|v|+p−1)+(|v|+r) = r+(s+1)|v|+s(p−1).
No unconstrained replacement graph, cohomology or frame is used.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights DiagonalRight
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S} {p r s n : ℤ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200

private theorem cupSharedTwistNeg {G : Type*} [AddCommGroup G] (i : ℤ) (a : G) :
    twist i (-a) = -twist i a := by
  unfold twist
  split <;> rfl

theorem audit_general_cup_shared_outer (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom d y).X p) (w : Walk L x d)
    (_h : v.deg+(p-1+w.deg)+(r+s)+1=n) :
    twist (s*(v.deg+(p-1)))
      (L.m (show ((v.deg+r)+p)+(w.deg+s)=n by omega)
        (finalFace f v a (n:=(v.deg+r)+p) (by omega)) (g w rfl)) +
      twist r (twist ((s+1)*v.deg)
        (L.m (show (v.deg+r)+(p+(w.deg+s))=n by omega) (f v rfl)
          (front g (.cons a w) (n:=p+(w.deg+s)) (by rw [deg_cons]; omega)))) = 0 := by
  let F := f v (n:=v.deg+r) rfl
  let G := g w (n:=w.deg+s) rfl
  have el : ((v.deg+r)+p)+(w.deg+s)=n := by omega
  have er : (v.deg+r)+(p+(w.deg+s))=n := by omega
  have assoc : L.m el (L.m rfl F a) G = L.m er F (L.m rfl a G) :=
    L.assoc rfl el F a G
  have ml : L.m el (twist (v.deg+r) (L.m rfl F a)) G =
      twist (v.deg+r) (L.m el (L.m rfl F a) G) :=
    twist_map ((L.m el).flip G) _ _
  have mr : L.m er F (twist (s*(p-1)) (L.m rfl a G)) =
      twist (s*(p-1)) (L.m er F (L.m rfl a G)) :=
    twist_map (L.m er F) _ _
  change twist (s*(v.deg+(p-1)))
      (L.m el (-(twist (v.deg+r) (L.m rfl F a))) G) +
    twist r (twist ((s+1)*v.deg) (L.m er F (twist (s*(p-1)) (L.m rfl a G)))) = 0
  rw [map_neg,LinearMap.neg_apply,ml,cupSharedTwistNeg,mr,
    ← twist_sum,← twist_sum,← twist_sum,assoc]
  rw [show s*(v.deg+(p-1))+(v.deg+r)=r+(s+1)*v.deg+s*(p-1) by ring,neg_add_cancel]

#print axioms audit_general_cup_shared_outer
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
