import HigherReconstruction.HHBarCharUpperProbe

noncomputable section
namespace HigherReconstruction
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalRect DiagonalEnriched
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 480000

namespace Characteristic.Upper

/-- An actual degreewise dg isomorphism. Both directions have
Koszul factor (−1)^(r·i); raw identification without this factor
would anticommute with d in odd shift. -/
def sign (m : ℤ) (M : Type*) [AddCommGroup M] [Module A M] : M →ₗ[A] M :=
  twist m LinearMap.id

theorem sign_eval {M : Type*} [AddCommGroup M] [Module A M] (m : ℤ) (x : M) :
    sign (A:=A) m M x = twist m x := by
  unfold sign twist; split <;> rfl

def raise (V : Probe A p) (r i : ℤ) : Ar V V i →ₗ[A] Ar (V.shift r) (V.shift r) i where
  toFun x := ⟨x.val, by
    intro m v h
    have a := x.property (m+r) v h
    rw [show m+r+i=m+i+r by omega] at a
    exact a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lower (V : Probe A p) (r i : ℤ) : Ar (V.shift r) (V.shift r) i →ₗ[A] Ar V V i where
  toFun x := ⟨x.val, by
    intro m v h
    have a := x.property (m-r) v
    change v ∈ V.obj.part (m-r+r) → x.val v ∈ V.obj.part (m-r+i+r) at a
    rw [sub_add_cancel, show m-r+i+r=m+i by omega] at a
    exact a h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem raise_d (V : Probe A p) (r i : ℤ) (x : Ar V V i) :
    (H (V.shift r) (V.shift r)).d i (raise V r i x) =
      twist r (raise V r (i+1) ((H V V).d i x)) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rw [hom_apply]
  change twist r V.obj.D (x.val v) - twist i (x.val (twist r V.obj.D v)) = _
  unfold twist
  split
  · exact (hom_apply V.obj V.obj i x v).symm
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg]
    change _ = -(((H V V).d i x).val v)
    rw [hom_apply]
    unfold twist; split <;> abel

def shiftIn (V : Probe A p) (r : ℤ) : Chain (H V V) (H (V.shift r) (V.shift r)) where
  app i := (raise V r i).comp (sign (r*i) _)
  comm i x := by
    simp only [LinearMap.comp_apply,sign_eval,raise_d,twist_map]
    rw [mul_add,mul_one,twist_sum]

def shiftOut (V : Probe A p) (r i : ℤ) :
    Ar (V.shift r) (V.shift r) i →ₗ[A] Ar V V i :=
  (lower V r i).comp (sign (r*i) _)

theorem out_in (r i : ℤ) (x : Ar V V i) :
    shiftOut V r i ((shiftIn V r).app i x) = x := by
  change lower V r i (sign (A:=A) _ _ (raise V r i (sign (A:=A) _ _ x))) = x
  simp only [sign_eval,twist_map]
  unfold twist; split
  · rfl
  · rw [neg_neg]; rfl

theorem in_out (r i : ℤ) (x : Ar (V.shift r) (V.shift r) i) :
    (shiftIn V r).app i (shiftOut V r i x) = x := by
  change raise V r i (sign (A:=A) _ _ (lower V r i (sign (A:=A) _ _ x))) = x
  simp only [sign_eval,twist_map]
  unfold twist; split
  · rfl
  · rw [neg_neg]; rfl

theorem first_twist (r : ℤ) (e : i+j=n) (x : Ar V W i) (y : Ar U V j) :
    op e (twist r x) y = twist r (op e x y) := by
  unfold twist; split
  · rfl
  · rw [map_neg,LinearMap.neg_apply]

theorem shift_mul (r : ℤ) (e : i+j=n) (x : Ar V V i) (y : Ar V V j) :
    (shiftIn V r).app n (op e x y) =
      op e ((shiftIn V r).app i x) ((shiftIn V r).app j y) := by
  subst n
  simp only [shiftIn,LinearMap.comp_apply,sign_eval,mul_add,twist_sum,twist_map]
  rw [DiagonalDual.twist_apply,← twist_sum, ← twist_sum,add_comm (r*j) (r*i)]
  rfl

#print axioms shift_mul
#print axioms out_in
#print axioms in_out


end Characteristic.Upper
end HigherReconstruction
