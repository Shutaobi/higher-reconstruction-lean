import HigherReconstruction.HHBarCharPairPoint

/-! Projecting or extending at one CAR pair respects both possible
statuses of each *other* pair: supercommutation or projection. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Car
open CompletedDiagonalOperators
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {c a b x y : Ops R V}


variable {d : Ops R V}
theorem common_mul (hx : delta b x = 0) (hy : delta b y = 0) : delta b (x*y) = 0 := by
  rw [delta_mul,hx,hy,zero_mul,mul_zero,add_zero]

theorem common_lift (hb : parity b = -b) (hc : delta b c = 0)
    (ha : delta b a = 0) (hx : delta b x = 0) :
    delta b (extend c a x) = 0 := by
  rw [extend,map_add,hx,common_mul (common_mul ha (flip hb hx)) hc,zero_add]

theorem lzero (ha : parity a = -a) (hab : delta b a = 0) (hx : b*x = 0) :
    b*(a*x) = 0 := by
  rw [delta_apply,ha,Point.negmul,sub_neg_eq_add] at hab
  rw [← mul_assoc,eq_neg_of_add_eq_zero_left hab,Point.negmul,mul_assoc,hx,mul_zero,neg_zero]

theorem rzero (ha : parity a = -a) (hab : delta b a = 0) (hx : x*b = 0) :
    (x*a)*b = 0 := by
  rw [delta_apply,ha,Point.negmul,sub_neg_eq_add,add_comm] at hab
  rw [mul_assoc,eq_neg_of_add_eq_zero_left hab,Point.mulneg,← mul_assoc,hx,zero_mul,neg_zero]

theorem other_project (P : Pair c a) (hc : delta b c = 0)
    (ha : delta b a = 0) (hx : Corner b d x) : Corner b d (c*a*x) := by
  constructor
  · rw [mul_assoc]
    exact lzero P.cOdd hc (lzero P.aOdd ha hx.1)
  · rw [mul_assoc,hx.2,mul_zero]

theorem other_extension (P : Pair c a) (Q : Pair b d) (ha : delta b a = 0)
    (hc : delta d c = 0) (hx : Corner b d x) : Corner b d (extend c a x) := by
  have t := Q.twistCorner hx
  constructor
  · rw [extend,mul_add,hx.1,zero_add,← mul_assoc b _ c,lzero P.aOdd ha t.1,zero_mul]
  · rw [extend,add_mul,hx.2,zero_add]
    exact rzero P.cOdd hc (by rw [mul_assoc,t.2,mul_zero])

theorem corner_sum (hx : Corner c a x) (hy : Corner c a y) : Corner c a (x+y) :=
  ⟨by rw [mul_add,hx.1,hy.1,add_zero],by rw [add_mul,hx.2,hy.2,add_zero]⟩

theorem corner_mul (hx : Corner c a x) (hy : Corner c a y) : Corner c a (x*y) :=
  ⟨by rw [← mul_assoc,hx.1,zero_mul],by rw [mul_assoc,hy.2,mul_zero]⟩

theorem corner_delta (P : Pair c a) (hd : parity d = -d)
    (dc : delta c d = 0) (da : delta a d = 0) (hx : Corner c a x) :
    Corner c a (delta d x) := by
  constructor
  · rw [delta_apply,mul_sub,lzero hd dc hx.1,← mul_assoc c,(P.twistCorner hx).1,zero_mul,sub_zero]
  · rw [delta_apply,sub_mul,mul_assoc d,hx.2,mul_zero,rzero hd da (P.twistCorner hx).2,sub_zero]

theorem common_delta (ha : parity a = -a) (hd : parity d = -d)
    (had : delta a d = 0) (hx : delta a x = 0) : delta a (delta d x) = 0 := by
  rw [delta_apply,hd,Point.negmul,sub_neg_eq_add] at had
  rw [polar ha hd (0:R) (by rw [scalar,map_zero,had]),hx,map_zero,neg_zero]

#print axioms other_extension
#print axioms corner_delta
#print axioms common_delta
end HigherReconstruction.Characteristic.K.Car
