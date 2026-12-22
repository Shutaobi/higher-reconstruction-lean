import HigherReconstruction.HHBarCharDGCornerLink

noncomputable section
namespace HigherReconstruction.Characteristic.Corner
open DiagonalTower DiagonalDGA DiagonalWeights DiagonalTensor DiagonalEnriched
universe u v
variable {k : Type u} [Field k] {B C : DiagonalDGA.Algebra.{u,v} k}
  {i j n r s : ℤ}
set_option maxHeartbeats 500000

open DiagonalRight
namespace Idem.Link
variable {P Q : Idem B} (E : Link P Q)

theorem recover (x : Q.c.X i) : E.symm.bare i (E.bare i x) = x := by
  have d := E.e
  apply Subtype.ext
  change B.m (show E.b+i+E.a=i by omega) (B.m rfl E.r (E.bare i x).val) E.l = x.val
  rw [assoc rfl _ rfl (show E.b+(i+E.a)=i by omega),E.back,
      ← assoc (show E.b+E.a=0 by omega) (zero_add i) (add_comm _ _) (by omega),
      E.rl,show B.m (zero_add i) Q.e x.val = x.val from x.property.1]

theorem bare_one : E.bare 0 Q.algebra.u = P.algebra.u := by
  apply Subtype.ext
  change B.m _ (B.m (show E.a+0=E.a+0 by rfl) E.l Q.e) E.r = P.e
  rw [assoc rfl _ (zero_add E.b) E.e,E.qr,E.lr]

theorem bare_mul (e : i+j=n) (x : Q.c.X i) (y : Q.c.X j) :
    E.bare n (Q.algebra.m e x y) = P.algebra.m e (E.bare i x) (E.bare j y) := by
  apply E.cancel
  rw [E.back]
  change B.m (add_comm _ _) E.l (B.m e x.val y.val) =
    B.m rfl (B.m e (E.bare i x).val (E.bare j y).val) E.l
  rw [assoc e rfl rfl (by omega),E.back,
      ← assoc rfl (show i+E.a+j=n+E.a by omega) (add_comm _ _) (by omega),
      E.back,assoc (add_comm _ _) _ e (add_comm _ _)]

theorem bare_d (x : Q.c.X i) :
    P.c.d i (E.bare i x) = twist E.a (E.bare (i+1) (Q.c.d i x)) := by
  apply Subtype.ext
  change B.c.d i (E.bare i x).val =
    (P.part _).subtype (twist E.a (E.bare (i+1) (Q.c.d i x)))
  rw [twist_map]
  change _ = twist E.a (E.bare (i+1) (Q.c.d i x)).val
  rw [E.raw,E.raw,B.leibniz,B.leibniz,E.dl,E.dr,map_zero,LinearMap.zero_apply,
    map_zero,twist_zero,add_zero,zero_add,twist_map,DiagonalDual.twist_apply]
  rw [B.assoc,B.assoc]
  rfl

#print axioms recover
#print axioms bare_mul
#print axioms bare_d
end Idem.Link


end HigherReconstruction.Characteristic.Corner
