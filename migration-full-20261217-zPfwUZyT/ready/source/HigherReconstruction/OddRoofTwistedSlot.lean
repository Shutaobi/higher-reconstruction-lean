import HigherReconstruction.OddRoofLinear

/-! The q-insertion homotopy as a twisted nullary coderivation.
The inserted letter has suspended degree zero, but the twist of the prefix
is the independent exponent character. Its slot map is therefore NOT a
degree-one coderivation with respect to the suspended grading. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Twist
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic HigherReconstruction.Characteristic.DiagonalBar
open scoped TensorProduct
variable {k A : Type*} [Field k] {g e : A → ℤ} {p : ℤ}
set_option maxHeartbeats 800000

variable {D : RawDG k g} {Q : L k A}

theorem sign_comm (g e : A → ℤ) (p r : ℤ) :
    (signOp (k:=k) g p).comp (signOp e r) = (signOp e r).comp (signOp g p) := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,LinearMap.comp_apply,signOp_word,signOp_word,map_smul,
    map_smul,signOp_word,signOp_word,smul_comm]

theorem sign_core (e : A → ℤ) :
    corestrict.comp (signOp (k:=k) e 1) = (push id e).comp corestrict := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,LinearMap.comp_apply,signOp_word,map_smul,corestrict_word]
  match w with
  | [] | _::_::_ => simp
  | [a] =>
    change koszulSign k (1*degree e [a]) • Finsupp.single a 1 = push id e (Finsupp.single a 1)
    rw [push_single,one_mul,show degree e [a] = e a by simp [degree],Finsupp.smul_single,
      smul_eq_mul,mul_one,one_mul]
    rfl

theorem sign_coderivation {z : Characteristic.Op k A} (hz : Form g p z) (e : A → ℤ)
    (he : rel id e 0 (Characteristic.read z) (Characteristic.read z)) :
    (signOp e 1).comp z = z.comp (signOp e 1) := by
  have coal : Coal (signOp (k:=k) e 1) := parity_coal _
  have a : Relative (signOp e 1) ((signOp e 1).comp (signOp g p)) ((signOp e 1).comp z) := by
    unfold Coal at coal
    rw [Relative,← LinearMap.comp_assoc,coal,LinearMap.comp_assoc,hz.2,
      ← LinearMap.comp_assoc,LinearMap.comp_add,← TensorProduct.map_comp,
      ← TensorProduct.map_comp,LinearMap.comp_id]
  have b : Relative (signOp e 1) ((signOp e 1).comp (signOp g p)) (z.comp (signOp e 1)) := by
    unfold Coal at coal
    rw [Relative,← LinearMap.comp_assoc,hz.2,LinearMap.comp_assoc,coal,
      ← LinearMap.comp_assoc,LinearMap.add_comp,← TensorProduct.map_comp,
      ← TensorProduct.map_comp,LinearMap.id_comp,sign_comm g e p 1]
  apply Relative.ext a b (signOp_one _ _) (by rw [LinearMap.comp_apply,signOp_one,signOp_one])
  rw [← LinearMap.comp_assoc,sign_core]
  apply ext_word
  intro w
  have hw := he w
  rw [zero_add,List.map_id] at hw
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    signOp_word,one_mul,map_smul,map_smul]
  exact hw

theorem sign_b (h : rel id e 0 D.m D.m) :
    (signOp e 1).comp D.b = D.b.comp (signOp e 1) :=
  sign_coderivation D.form e (by rwa [D.b_read])

theorem put_grade {a : ℤ} (h : Grade g a Q) (e : A → ℤ) (w : List A) :
    put e 1 Q (word w) ∈ Homogeneous k g (degree g w + a) := by
  have hx := letter_grade h
  induction w with
  | nil =>
    rw [word_nil,put_one,show degree g []+a=a by simp [degree]]
    exact hx
  | cons b w ih =>
    rw [put_cons]
    apply Submodule.add_mem
    · rw [add_comm]
      exact grade_mul hx (word_grade g (b::w))
    · apply Submodule.smul_mem
      rw [show degree g (b::w)+a=degree g [b]+(degree g w+a) by simp [degree,add_assoc]]
      exact grade_mul (word_grade g [b]) ih

theorem put_comm_sign (h : Grade g 0 Q) (e : A → ℤ) (p : ℤ) :
    (signOp g p).comp (put e 1 Q) = (put e 1 Q).comp (signOp g p) := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,LinearMap.comp_apply,signOp_grade _ (put_grade h e w),
    add_zero,signOp_word,map_smul]

theorem twisted_relative {X Y : Characteristic.Op k A}
    (hx : Relative LinearMap.id (signOp g 1) X)
    (hy : Relative LinearMap.id (signOp e 1) Y)
    (hxy : (signOp g 1).comp Y = Y.comp (signOp g 1))
    (hyx : (signOp e 1).comp X = X.comp (signOp e 1)) :
    Relative LinearMap.id ((signOp g 1).comp (signOp e 1)) (X.comp Y - Y.comp X) := by
  have a := sign_comm (k:=k) e g 1 1
  rw [Relative,LinearMap.comp_sub,← LinearMap.comp_assoc,hx,← LinearMap.comp_assoc,hy,
    LinearMap.comp_assoc,hy,LinearMap.comp_assoc (f:=X),hx,← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc]
  simp only [LinearMap.add_comp,LinearMap.comp_add,← TensorProduct.map_comp,LinearMap.id_comp,
    LinearMap.comp_id,tm_sub_left,tm_sub_right,LinearMap.sub_comp,hxy,hyx,a]
  abel

theorem put_detect (h : rel id e 0 D.m D.m) (hq : Grade g 0 Q)
    (z : ∀ v, D.project (put e 1 Q v) = 0) : D.b.comp (put e 1 Q) = (put e 1 Q).comp D.b := by
  apply sub_eq_zero.mp
  apply (twisted_relative D.form.2 (put_relative e 1 Q) (put_comm_sign hq e 1)
    (sign_b h)).detect rfl (by rw [LinearMap.comp_apply,signOp_one,signOp_one])
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    map_sub,put_read,D.form.counit_zero,zero_smul,sub_zero,LinearMap.zero_apply]
  exact z v

#print axioms sign_coderivation
#print axioms sign_b
#print axioms put_grade
#print axioms twisted_relative
#print axioms put_detect
end HigherReconstruction.OddRoof.Taylor.Twist
