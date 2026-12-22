import HigherReconstruction.OddRoofLinear

/-! The graded Lie operations on actual Taylor cochains, via the
commutator of their coderivations. The signs are shifted Lie degrees. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic
variable {k A : Type*} [Field k] {g : A → ℤ} {p : ℤ}
set_option maxHeartbeats 900000

variable {q r : ℤ} {f h t : Co k A}

def commOp (p q : ℤ) :
    Characteristic.Op k A →ₗ[k] Characteristic.Op k A →ₗ[k] Characteristic.Op k A :=
  LinearMap.mk₂ k (Characteristic.comm p q)
    (by intro D E F; simp only [Characteristic.comm,LinearMap.comp_add,
          LinearMap.add_comp,smul_add]; abel)
    (by intro c D E; rw [Characteristic.comm,Characteristic.comm,
          LinearMap.comp_smul,LinearMap.smul_comp,smul_comm (koszulSign k (p*q)) c,smul_sub])
    (by intro D E F; simp only [Characteristic.comm,LinearMap.comp_add,
          LinearMap.add_comp,smul_add]; abel)
    (by intro c D E; rw [Characteristic.comm,Characteristic.comm,
          LinearMap.comp_smul,LinearMap.smul_comp,smul_comm (koszulSign k (p*q)) c,smul_sub])

theorem comm_product (p q r : ℤ) (D E F : Characteristic.Op k A) :
    commOp p (q+r) D (E.comp F) =
      (commOp p q D E).comp F + koszulSign k (p*q) • E.comp (commOp p r D F) := by
  change Characteristic.comm p (q+r) D (E.comp F) =
    (Characteristic.comm p q D E).comp F + koszulSign k (p*q) • E.comp (Characteristic.comm p r D F)
  simp only [Characteristic.comm,LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.smul_comp,
    LinearMap.comp_smul,LinearMap.comp_assoc,mul_add,koszulSign_add,smul_sub,smul_smul]
  abel

theorem jacobi_op (p q r : ℤ) (D E F : Characteristic.Op k A) :
    commOp p (q+r) D (commOp q r E F) =
      commOp (p+q) r (commOp p q D E) F +
        koszulSign k (p*q) • commOp q (p+r) E (commOp p r D F) := by
  have h : koszulSign k (p*q) * koszulSign k (q*(p+r)) = koszulSign k (q*r) := by
    rw [mul_add,mul_comm q p,koszulSign_add,← mul_assoc,sign_square,one_mul]
  have step (l m : ℤ) (X Y : Characteristic.Op k A) :
      commOp l m X Y = X.comp Y - koszulSign k (l*m) • Y.comp X := rfl
  rw [step q r E F,map_sub,map_smul,comm_product,add_comm q r,comm_product,step (p+q) r,
    step q (p+r),smul_sub,smul_smul,h,add_mul,koszulSign_add,mul_comm (koszulSign k (p*r)),
    smul_add,smul_smul]
  abel

def bracketL (g : A → ℤ) (p q : ℤ) : Co k A →ₗ[k] Co k A →ₗ[k] Co k A where
  toFun f := readL.comp ((commOp p q (packL g p f)).comp (packL g q))
  map_add' f h := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,map_add,LinearMap.add_apply]
  map_smul' c f := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply]

theorem bracketL_eval (g : A → ℤ) (p q : ℤ) (f h : Co k A) :
    bracketL g p q f h = bracket g p q f h := read_bracket _ _ _ _ _

theorem skew (g : A → ℤ) (p q : ℤ) (f h : Co k A) :
    bracket g p q f h = -(koszulSign k (p*q) • bracket g q p h f) := by
  rw [← read_bracket,← read_bracket,comm_flip]
  exact (map_neg (readL (k:=k) (A:=A)) _).trans
    (congrArg Neg.neg (map_smul (readL (k:=k) (A:=A)) _ _))

theorem pack_bracket (hf : ArrayGraded g p f) (hh : ArrayGraded g q h) :
    pack g (p+q) (bracket g p q f h) = commOp p q (pack g p f) (pack g q h) := by
  rw [← read_bracket]
  exact ((pack_form hf).comm (pack_form hh)).read_pack

theorem jacobi (hf : ArrayGraded g p f) (hh : ArrayGraded g q h) (ht : ArrayGraded g r t) :
    bracket g p (q+r) f (bracket g q r h t) =
      bracket g (p+q) r (bracket g p q f h) t +
        koszulSign k (p*q) • bracket g q (p+r) h (bracket g p r f t) := by
  rw [← read_bracket,pack_bracket hh ht,← read_bracket (bracket g p q f h),
    pack_bracket hf hh,← read_bracket h (bracket g p r f t),pack_bracket hf ht]
  have j := congrArg (readL (k:=k) (A:=A)) (jacobi_op p q r (pack g p f) (pack g q h) (pack g r t))
  rw [map_add,map_smul] at j
  exact j

theorem δ_derivation (D : RawDG k g) (hf : ArrayGraded g p f) (hh : ArrayGraded g q h) :
    δ D (p+q) (bracket g p q f h) =
      bracket g (p+1) q (δ D p f) h + koszulSign k p • bracket g p (q+1) f (δ D q h) := by
  have hb : ArrayGraded g 1 D.m := by rw [← D.b_read]; exact D.bar.form.read_grade
  rw [δ_eval,δ_eval,δ_eval,differential,differential,differential,add_comm p 1,add_comm q 1]
  simpa only [one_mul] using jacobi hb hf hh

#print axioms bracketL_eval
#print axioms skew
#print axioms jacobi
#print axioms δ_derivation
end HigherReconstruction.OddRoof.Taylor
