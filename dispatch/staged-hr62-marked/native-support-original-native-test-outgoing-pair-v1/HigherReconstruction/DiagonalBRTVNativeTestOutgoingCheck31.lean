import HigherReconstruction.DiagonalBRTVNativeOutgoingPair31
import HigherReconstruction.DiagonalEnhancementHom

/-! The actual contravariant check sends z to the literal pair
(z i,z h), on all cochains. Its chain law uses the originally named
dh=i f and the same graded table composition. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTower DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S} {X Y Z : S}
  (c : L.Test X Y Z) (W : S)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def actualNativeTestOutgoingCheck31 :
    Chain (actualNativeStepGradeCochain31 (L.hom Z W)) (actualNativeOutgoingPair31 (Table.pre W c.f)) where
  app p := ((L.m (add_zero (p+1))).flip c.i.val).prod
    ((L.m (show (p+1)+(-1)=p by omega)).flip c.h)
  comm p z := by
    rw [actualNativeOutgoingPair_d31]
    apply Prod.ext
    · exact (Table.pre W c.i).comm (p+1) z
    · have e : p+1+(-1)=p := by omega
      have e' : p+1+1+(-1)=p+1 := by omega
      change (L.hom X W).d p (L.m e z c.h) -
          twist (p+1) (L.m (add_zero (p+1)) (L.m (add_zero (p+1)) z c.i.val) c.f.val) =
        L.m e' ((L.hom Z W).d (p+1) z) c.h
      rw [L.leibniz,c.dh,← L.reassoc (add_zero (p+1)) (add_zero (p+1)) (zero_add 0) (add_zero (p+1))
        z c.i.val c.f.val,add_sub_cancel_right]

theorem actualNativeTestOutgoingCheck_read31 (p : ℤ) (z : (L.hom Z W).X (p+1)) :
    (actualNativeTestOutgoingCheck31 c W).app p z =
      (L.m (add_zero (p+1)) z c.i.val, L.m (show (p+1)+(-1)=p by omega) z c.h) := rfl

#print axioms actualNativeTestOutgoingCheck31
#print axioms actualNativeTestOutgoingCheck_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
