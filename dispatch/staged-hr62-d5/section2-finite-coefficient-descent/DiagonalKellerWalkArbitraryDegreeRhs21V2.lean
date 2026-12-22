import HigherReconstruction.DiagonalWalkLow

/-! The first and unary coefficients in the original ordinary walk
complex, at arbitrary integer Hochschild degree. The three terms of
the unary differential retain their original order and signs. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower DiagonalWeights

universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y : S} {p r n : ℤ}

def ordinaryWalkHeadAtDegree21 (f : TermsAt L r) (x : S) : (L.hom x x).X r :=
  f (.nil x) (by rw [deg_nil,zero_add])

theorem ordinaryWalkHeadAtDegree_closed21 {f : TermsAt L r} (hf : Closed f) (x : S) :
    (L.hom x x).d r (ordinaryWalkHeadAtDegree21 f x) = 0 :=
  (hf (n:=r) (.nil x) (by rw [deg_nil,zero_add])).trans
    (rhs_empty (n:=r+1) (x:=x) f (congrArg (fun j : ℤ => j+1) (zero_add r)))

private theorem m_head_right_degree21 (f : TermsAt L r) (a : (L.hom x y).X p)
    {j : ℤ} (e : 0+r=j) (h : p+j=n) :
    L.m h a (f (.nil x) e) =
      L.m (show p+r=n by omega) a (ordinaryWalkHeadAtDegree21 f x) := by
  have hj : j = r := by omega
  cases hj
  rfl

private theorem m_head_left_degree21 (f : TermsAt L r) (a : (L.hom x y).X p)
    {j : ℤ} (e : 0+r=j) (h : j+p=n) :
    L.m h (f (.nil y) e) a =
      L.m (show r+p=n by omega) (ordinaryWalkHeadAtDegree21 f y) a := by
  have hj : j = r := by omega
  cases hj
  rfl

theorem ordinaryWalk_rhs_one_atDegree21 (f : TermsAt L r) (a : (L.hom x y).X p)
    (h : p-1+0+r+1=n) :
    rhs f (cons a (.nil x)) h =
      twist (r*(p-1)) (L.m (show p+r=n by omega) a (ordinaryWalkHeadAtDegree21 f x)) +
      (-twist r (f (cons ((L.hom x y).d p a) (.nil x)) (n:=n)
          (by rw [deg_cons,deg_nil]; omega)) +
        -twist r (L.m (show r+p=n by omega) (ordinaryWalkHeadAtDegree21 f y) a)) := by
  rw [rhs,front_cons,scan_cons,following_nil,scan_nil,inside,finalFace,Slot,
    m_head_right_degree21,m_head_left_degree21]
  simp

#print axioms ordinaryWalkHeadAtDegree21
#print axioms ordinaryWalkHeadAtDegree_closed21
#print axioms ordinaryWalk_rhs_one_atDegree21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
