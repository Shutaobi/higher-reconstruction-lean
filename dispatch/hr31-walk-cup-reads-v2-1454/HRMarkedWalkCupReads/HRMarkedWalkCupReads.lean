import HigherReconstruction.HRMarkedWalkCupTransport
import HigherReconstruction.HRMarkedNativeCupLeibniz
import HigherReconstruction.DiagonalSignedDefect

/-!
# The original signed words read exactly as the tensor cup

The prefix already passed is retained as literal left multiplication
on the input word, before applying the same signOp as in the native
tensor Leibniz proof. This verifies both empty cuts and every
nonempty cut on the original Frame. It does not instantiate P₀.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch
open scoped TensorProduct

universe u v w
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
  {p q n : ℤ} {x y z m : Unit}
local notation "B" => (Table.single U)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500

private theorem convPrepend (D : RawDG k g) (F G : Co k A) (a : L k A) (w : V k A) :
    conv D F G (letter a * w) =
      D.mul (F 1) (G (letter a*w)) + conv D (F.comp (leftMul (letter a))) G w := by
  simp only [conv,LinearMap.comp_apply,deconcat_letter_mul,map_add,
    TensorProduct.map_tmul,TensorProduct.lift.tmul]
  rw [← LinearMap.comp_apply (TensorProduct.map F G)
    (TensorProduct.map (LinearMap.mul k (V k A) (letter a)) LinearMap.id) (deconcat w),
    ← TensorProduct.map_comp,LinearMap.comp_id]; rfl

private theorem scanReadNil (f : TermsAt B (p+1)) (h : TermsAt B (q+1))
    (v : Walk B x z) (e : v.deg+0+((p+1)+(q+1))=n) :
    auditCupScan f h v (.nil x) e = auditCupPiece f h v (.nil x) e := rfl

private theorem scanReadCons {i : ℤ} (f : TermsAt B (p+1)) (h : TermsAt B (q+1))
    (v : Walk B y z) (a : U.c.X i) (w : Walk B x m)
    (e : v.deg+(i-1+w.deg)+((p+1)+(q+1))=n) :
    auditCupScan f h v (.cons (y:=m) (z:=y) a w) e =
      auditCupPiece f h v (.cons a w) e +
        auditCupScan f h (v.append (.cons a (.nil m))) w
          (by rw [deg_append,deg_cons,deg_nil]; omega) := rfl

variable {N} {F G : Co k A} {f : TermsAt B (p+1)} {h : TermsAt B (q+1)}
  (j : Reads N f F) (l : Reads N h G)

include j l in
theorem Reads.audit_cup_piece (v : Walk B y z) (w : Walk B x y)
    (e : v.deg+w.deg+((p+1)+(q+1))=n) :
    N.encode n (auditCupPiece (k:=k) (L:=B) (r:=p+1) (s:=q+1) f h v w e) =
      D.mul (((F.comp (signOp g (q+1))).comp (leftMul (spell N v))) 1)
        (G (spell N w)) := by
  rw [auditCupPiece,twist_as_sign (k:=k),map_smul,N.mul,j _ _,l _ _]
  simp only [LinearMap.comp_apply,leftMul_apply,mul_one,
    signOp_grade _ (spell_grade N v),map_smul,LinearMap.smul_apply]

include j l in
theorem Reads.audit_cup_scan (v : Walk B y z) (w : Walk B x y)
    (e : v.deg+w.deg+((p+1)+(q+1))=n) :
    N.encode n (auditCupScan (k:=k) (L:=B) (r:=p+1) (s:=q+1) f h v w e) =
      conv D ((F.comp (signOp g (q+1))).comp (leftMul (spell N v))) G (spell N w) := by
  induction w with
  | nil => rw [scanReadNil,Reads.audit_cup_piece j l,spell_nil,conv_one]
  | @cons i d j₀ a w ih =>
    rw [scanReadCons,map_add,Reads.audit_cup_piece j l,ih,spell_cons,convPrepend]
    have E : (F.comp (signOp g (q+1))).comp
        (leftMul (spell N (v.append (.cons (y:=i) (z:=d) a (.nil i))))) =
        ((F.comp (signOp g (q+1))).comp (leftMul (spell N v))).comp
          (leftMul (letter (N.encode j₀ a))) := by
      apply LinearMap.ext
      intro u
      simp only [LinearMap.comp_apply,leftMul_apply,spell_append,spell_cons,spell_nil,
        mul_one,mul_assoc]
    rw [E]

/-- Write the ordinary sum of degrees in the project's shifted form. -/
def auditWalkCupShifted {S : Type w} {L₀ : Table.{u,max u v,w} k S}
    (f : TermsAt L₀ (p+1)) (h : TermsAt L₀ (q+1)) : TermsAt L₀ ((p+q+1)+1) :=
  fun w e => auditWalkCup f h w (by omega)

include j l in
theorem Reads.audit_walk_cup :
    Reads (p:=p+q+1) N (auditWalkCupShifted (k:=k) (L₀:=B) (p:=p) (q:=q) f h)
      (NativeCup.auditTensorCup D (q+1) F G) := by
  intro x y n w e
  change N.encode n (auditCupScan (k:=k) (L:=B) (r:=p+1) (s:=q+1) f h (.nil y) w
    (by rw [deg_nil,zero_add]; omega)) = _
  rw [Reads.audit_cup_scan j l]
  unfold NativeCup.auditTensorCup
  rw [spell_nil]
  have E : leftMul (1 : V k A) = LinearMap.id := by
    apply LinearMap.ext
    intro t
    rw [leftMul_apply,one_mul,LinearMap.id_apply]
  rw [E,LinearMap.comp_id]

#print axioms Reads.audit_cup_piece
#print axioms Reads.audit_cup_scan
#print axioms Reads.audit_walk_cup
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
