import HigherReconstruction.HRMarkedWalkCupTransport

/-!
# The local multiplication sign of an input face in either cup factor

A unary differentiation, or merging two adjacent arrows, raises
the suspended word degree of the affected factor by one. The two
identities fix exactly how its original signed linear term crosses
the literal Table multiplication. They do not enumerate or sum
the input faces.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights DiagonalRight
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z : S} {i j n : ℤ}
set_option maxHeartbeats 1500000

private theorem cupTwistEven {G : Type*} [AddCommGroup G] (s : ℤ) (a : G) :
    twist (2*s) a = a := by
  have h : (2*s)%2=0 := by omega
  simp only [twist,h,if_true]

theorem audit_general_cup_left_input_sign (h : i+j=n) (a : (L.hom y z).X i)
    (b : (L.hom x y).X j) (r s preDeg cutDeg : ℤ) :
    twist (preDeg+(r+s)) (twist (s*(cutDeg+1)) (L.m h a b)) =
      twist (s*cutDeg) (L.m h (twist (preDeg+r) a) b) := by
  have H : L.m h (twist (preDeg+r) a) b =
      twist (preDeg+r) (L.m h a b) := twist_map ((L.m h).flip b) _ _
  rw [H,← twist_sum,← twist_sum,
    show preDeg+(r+s)+s*(cutDeg+1)=s*cutDeg+(preDeg+r)+2*s by ring,
    twist_sum,cupTwistEven]

theorem audit_general_cup_right_input_sign (h : i+j=n) (a : (L.hom y z).X i)
    (b : (L.hom x y).X j) (r s preDeg cutDeg : ℤ) :
    twist (cutDeg+preDeg+(r+s)) (twist (s*cutDeg) (L.m h a b)) =
      twist r (twist ((s+1)*cutDeg) (L.m h a (twist (preDeg+s) b))) := by
  have H : L.m h a (twist (preDeg+s) b) =
      twist (preDeg+s) (L.m h a b) := twist_map (L.m h a) _ _
  rw [H,← twist_sum,← twist_sum,← twist_sum,
    show cutDeg+preDeg+(r+s)+s*cutDeg=r+(s+1)*cutDeg+(preDeg+s) by ring]

#print axioms audit_general_cup_left_input_sign
#print axioms audit_general_cup_right_input_sign
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
