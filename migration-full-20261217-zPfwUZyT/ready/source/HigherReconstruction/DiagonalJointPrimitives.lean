import HigherReconstruction.DiagonalJointRetraction
import HigherReconstruction.DiagonalJointLimit

/-! # A primitive on the first unsolved arity in the kernel of restriction -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
namespace BarArrow
open Arity
variable {F : BarArrow X Y}
namespace Contraction
variable (L : Contraction F)
variable {n : ℕ} {a : Op k A} {b : Op k B}

theorem diff_fil {x : Op k B} (f : Filtered Y.b) (w : Fil n x) (p : ℤ) :
    Fil n (Y.diff p x) := by
  intro l hl
  rw [Y.diff_eq,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    w l hl,w.kill (f (word_short l hl)),map_zero,smul_zero,sub_zero]

theorem shifted (hb : Form h p b) : Shift h h (p-1) (b.comp L.H) := by
  intro i x hx
  rw [LinearMap.comp_apply,show i+(p-1)=i+(-1)+p by omega]
  exact hb.grade (L.gradeH hx)

theorem diff_hom (x : Words k B) :
    (Y.diff (-1) L.H) x = Y.b (L.H x) + L.H (Y.b x) := by
  rw [AlgebraBar.diff_eq,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,show koszulSign k (-1) = -1 by rw [koszulSign,if_neg (by decide)],
    neg_one_smul,sub_neg_eq_add]

include L in
theorem kernel_leading (c : Y.diff p b = 0)
    (j : F.Joint 0 b) (low : Fil n b) {x : Words k B} (hx : x ∈ Short k B (n+1)) :
    Y.diff (p-1) (b.comp L.H) x = koszulSign k p • b x := by
  have e := low.kill (L.hom_filter hx)
  rw [map_sub,map_sub,j,LinearMap.zero_apply,map_zero,sub_zero,sub_eq_zero] at e
  rw [sub_eq_add_neg,Y.diff_comp,c,LinearMap.zero_comp,zero_add,LinearMap.smul_apply,
    LinearMap.comp_apply,L.diff_hom,e]

include L in
theorem kernel_step (hb : Form h p b) (c : Y.diff p b = 0)
    (j : F.Joint 0 b) (low : Fil n b) :
    ∃ d : Op k B, Form h (p-1) d ∧ F.Joint 0 d ∧ Fil n d ∧ Fil (n+1) (b - Y.diff (p-1) d) := by
  let d := Arity.lift h (p-1) (b.comp L.H)
  have hd : Form h (p-1) d := lift_form (L.shifted hb)
  have u : Fil n (b.comp L.H) := fun w hw => low.kill (L.shortH (word_short w hw))
  have m : Fil (n+1) (d - b.comp L.H) := by
    apply lift_compatible (L.shifted hb) u
    intro x hx
    exact form_leading hb low (L.shortH hx)
  have jd : F.Joint 0 d := by
    apply (L.joint_iff (p:=p-1) (Submodule.zero_mem (forms k g _)) hd).mpr
    intro x
    rw [show d=Arity.lift h (p-1) (b.comp L.H) from rfl,lift_read,LinearMap.comp_apply,
      L.annihilate,map_zero,map_zero,LinearMap.zero_apply,map_zero,map_zero]
  refine ⟨koszulSign k p • d,Submodule.smul_mem (forms k h _) _ hd,?_,?_,?_⟩
  · intro x
    rw [LinearMap.smul_apply,jd,LinearMap.zero_apply,map_zero,smul_zero]
  · intro w hw
    unfold d
    rw [LinearMap.smul_apply,lift_fil (L.shifted hb) u w hw,smul_zero]
  · have h₁ := diff_fil L.shortY m (p-1)
    intro w hw
    have e := h₁ w hw
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at e
    rw [LinearMap.sub_apply,map_smul,LinearMap.smul_apply,e,
      L.kernel_leading c j low (word_short w hw),smul_smul,sign_square,one_smul,sub_self]

#print axioms kernel_step
end Contraction
end BarArrow
end HigherReconstruction.Characteristic
end
