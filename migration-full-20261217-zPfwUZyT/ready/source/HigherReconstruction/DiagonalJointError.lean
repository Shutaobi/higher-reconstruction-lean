import HigherReconstruction.DiagonalJointRetraction

/-! # The error of intertwining is a relative coderivation -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
namespace BarArrow
open Arity
variable {F : BarArrow X Y}

def error (F : BarArrow X Y) (a : Op k A) (b : Op k B) := b.comp F.f - F.f.comp a

theorem error_apply (a : Op k A) (b : Op k B) (x : Words k A) :
    F.error a b x = b (F.f x) - F.f (a x) := rfl

theorem relative_sub {T U D E : Words k A →ₗ[k] Words k B}
    (r : Relative T U D) (s : Relative T U E) : Relative T U (D-E) := by
  have f : TensorProduct.map (D-E) T = TensorProduct.map D T - TensorProduct.map E T := by
    apply TensorProduct.ext'
    intro x y
    simp only [TensorProduct.map_tmul,LinearMap.sub_apply,TensorProduct.sub_tmul]
  have g : TensorProduct.map U (D-E) = TensorProduct.map U D - TensorProduct.map U E := by
    apply TensorProduct.ext'
    intro x y
    simp only [TensorProduct.map_tmul,LinearMap.sub_apply,TensorProduct.tmul_sub]
  unfold Relative at *
  rw [LinearMap.comp_sub,r,s,f,g]
  simp only [LinearMap.add_comp,LinearMap.sub_comp]
  abel

namespace Contraction
variable (L : Contraction F)
variable {n : ℕ} {a : Op k A} {b : Op k B}

include L in
theorem error_first (ha : Form g p a) (hb : Form h p b) (m : Fil n (F.error a b))
    {x : Words k A} (hx : x ∈ Short k A (n+1)) :
    letter (corestrict (F.error a b x)) = F.error a b x :=
  leading (relative_sub (L.relative_pre hb) (L.relative_post ha)) F.unit
    (by rw [LinearMap.comp_apply,signOp_one,F.unit]) m hx

include L in
theorem error_grade (ha : Form g p a) (hb : Form h p b) : Shift g h p (F.error a b) := by
  intro i x hx
  exact Submodule.sub_mem _ (hb.grade (L.gradeF hx)) (L.gradeF (ha.grade hx))

theorem error_homotopy {t : Op k A} (j : F.Joint t (Y.diff p b))
    (a : Op k A) (v : Words k A) :
    L.H (Y.b (F.error a b v)) = koszulSign k p • L.H (F.error a b (X.b v)) := by
  have h := j v
  rw [Y.diff_eq,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,F.chain,sub_eq_iff_eq_add] at h
  rw [error_apply,error_apply,map_sub,h,F.chain,map_sub,map_add,L.annihilate,
    L.annihilate,map_sub,L.annihilate,map_smul,zero_add,sub_zero,sub_zero]

theorem hom_left (ha : Form g p a) (hb : Form h p b) :
    Shift h h (p-1) (L.H.comp ((F.error a b).comp L.G)) := by
  intro i x hx
  rw [show i+(p-1)=i+p+(-1) by omega]
  exact L.gradeH (L.error_grade ha hb (L.gradeG hx))

theorem hom_right (ha : Form g p a) (hb : Form h p b) :
    Shift g g p (L.G.comp (F.error a b)) :=
  fun {_ _} hx => L.gradeG (L.error_grade ha hb hx)

#print axioms error_first
#print axioms error_homotopy
end Contraction
end BarArrow
end HigherReconstruction.Characteristic
end
