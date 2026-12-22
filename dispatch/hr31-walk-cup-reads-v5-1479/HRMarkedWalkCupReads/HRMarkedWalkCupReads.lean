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

variable {N}

theorem Reads.audit_cup_piece {f₀ : TermsAt B (p+1)} {h₀ : TermsAt B (q+1)}
    {F₀ G₀ : Co k A} (jf : Reads N f₀ F₀) (jh : Reads N h₀ G₀)
    (v : Walk B y z) (w : Walk B x y)
    (e : v.deg+w.deg+((p+1)+(q+1))=n) :
    Frame.encode N n (auditCupPiece (k:=k) (L:=B) (r:=p+1) (s:=q+1) f₀ h₀ v w e) =
      D.mul (((F₀.comp (signOp g (q+1))).comp (leftMul (spell N v))) 1)
        (G₀ (spell N w)) := by
  let en : (v.deg+(p+1))+(w.deg+(q+1))=n := by omega
  change Frame.encode N n (DiagonalWeights.twist ((q+1)*v.deg)
    (U.m en (f₀ v rfl) (h₀ w rfl))) = _
  rw [twist_as_sign (k:=k),map_smul,Frame.mul N,jf v rfl,jh w rfl]
  simp only [LinearMap.comp_apply,leftMul_apply,mul_one,
    signOp_grade _ (spell_grade N v),map_smul,LinearMap.smul_apply]

theorem Reads.audit_cup_scan {f₀ : TermsAt B (p+1)} {h₀ : TermsAt B (q+1)}
    {F₀ G₀ : Co k A} (jf : Reads N f₀ F₀) (jh : Reads N h₀ G₀)
    (v : Walk B y z) (w : Walk B x y)
    (e : v.deg+w.deg+((p+1)+(q+1))=n) :
    Frame.encode N n (auditCupScan (k:=k) (L:=B) (r:=p+1) (s:=q+1) f₀ h₀ v w e) =
      conv D ((F₀.comp (signOp g (q+1))).comp (leftMul (spell N v))) G₀ (spell N w) := by
  induction w with
  | nil =>
    have cut := scanReadNil (k:=k) (U:=U) (p:=p) (q:=q) f₀ h₀ v e
    rw [cut,Reads.audit_cup_piece (k:=k) (p:=p) (q:=q) jf jh,spell_nil,conv_one]
  | @cons i d j₀ a w ih =>
    have cut := scanReadCons (k:=k) (U:=U) (p:=p) (q:=q) (m:=i) f₀ h₀ v a w e
    have here := Reads.audit_cup_piece (k:=k) (p:=p) (q:=q) jf jh v
      (.cons (y:=i) (z:=d) a w) e
    have tail := ih (v.append (.cons (y:=i) (z:=d) a (.nil i))) (by
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at e
      omega)
    rw [cut,map_add,here,tail,spell_cons,convPrepend]
    have E : (F₀.comp (signOp g (q+1))).comp
        (leftMul (spell N (v.append (.cons (y:=i) (z:=d) a (.nil i))))) =
        ((F₀.comp (signOp g (q+1))).comp (leftMul (spell N v))).comp
          (leftMul (letter (Frame.encode N j₀ a))) := by
      apply LinearMap.ext
      intro u
      simp only [LinearMap.comp_apply,leftMul_apply,spell_append,spell_cons,spell_nil,
        mul_one,mul_assoc]
    rw [E]

/-- Write the ordinary sum of degrees in the project's shifted form. -/
def auditWalkCupShifted {S : Type w} {L₀ : Table.{u,max u v,w} k S}
    (f : TermsAt L₀ (p+1)) (h : TermsAt L₀ (q+1)) : TermsAt L₀ ((p+q+1)+1) :=
  fun w e => auditWalkCup f h w (by omega)

theorem Reads.audit_walk_cup {f₀ : TermsAt B (p+1)} {h₀ : TermsAt B (q+1)}
    {F₀ G₀ : Co k A} (jf : Reads N f₀ F₀) (jh : Reads N h₀ G₀) :
    Reads (p:=p+q+1) N (auditWalkCupShifted (k:=k) (L₀:=B) (p:=p) (q:=q) f₀ h₀)
      (NativeCup.auditTensorCup D (q+1) F₀ G₀) := by
  intro a b n w e
  have en : (Walk.nil (L:=B) b).deg+w.deg+((p+1)+(q+1))=n := by
    rw [deg_nil,zero_add]
    omega
  change Frame.encode N n (auditCupScan (k:=k) (L:=B) (r:=p+1) (s:=q+1) f₀ h₀
    (.nil b) w en) = _
  have H := Reads.audit_cup_scan (k:=k) (p:=p) (q:=q) jf jh (.nil b) w en
  have E : BarMarked.leftMul (1 : V k A) = (LinearMap.id : V k A →ₗ[k] V k A) := by
    apply LinearMap.ext
    intro t
    change (1 : V k A) * t = t
    exact one_mul t
  rw [spell_nil,E,LinearMap.comp_id] at H
  exact H

#print axioms Reads.audit_cup_piece
#print axioms Reads.audit_cup_scan
#print axioms Reads.audit_walk_cup
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
