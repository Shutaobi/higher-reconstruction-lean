import HigherReconstruction.HHBarCharOrderedDiff

/-! The adjacent face, including its orientation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Ordered
variable {D : RawDG k g} {s r : ℤ} {x y : L k A}
set_option maxHeartbeats 1100000


theorem reads_pair (D : RawDG k g) (hx : Grade g 0 x) (s : ℤ) (y : L k A)
    (w : List A) :
    corestrict (D.b (pair g x y s (word w))) = counit k A (word w) • D.mul x y := by
  cases w with
  | nil =>
    rw [word_nil,pair_one,map_one,one_smul]
    have h := D.presentation.on_two x y 0 hx
    rw [sign_zero,one_smul] at h
    exact h
  | cons a w =>
    rw [counit_word]
    change _ = (0:k) • D.mul x y
    rw [zero_smul]
    exact linear_kill (corestrict.comp D.b) (P:=fun v => 3 ≤ v.length)
      (fun w h => (D.project_word w).trans (D.higher w h))
      (atLeast_mono (m:=3) (pair_min g x y s (a::w)) (by simp only [List.length_cons]; omega))

theorem product (hx : put g 0 x ∈ D.bar.cycles 0) (hy : put g s y ∈ D.bar.cycles s) :
    D.bar.diff s (pair g x y s) = put g (s+1) (D.mul x y) := by
  apply Relative.ext (pair_relative hx hy) (put_relative _ _ _) rfl (signOp_one _ _)
  apply ext_word
  intro w
  have e : corestrict (pair g x y s (D.bar.b (word w))) = 0 :=
    LinearMap.congr_fun (pair_core g x y s) _
  rw [LinearMap.comp_apply,AlgebraBar.diff_eq,LinearMap.sub_apply,map_sub,
    LinearMap.smul_apply,map_smul,LinearMap.comp_apply,LinearMap.comp_apply,e,smul_zero,sub_zero,LinearMap.comp_apply,put_read]
  exact reads_pair D ((DG.strict_iff D.presentation _ _).mp hx).1 _ _ _

theorem conv_pair (D : RawDG k g) (x y : L k A) (s : ℤ) (f h : Co k A) (v : V k A) :
    conv D f h (pair g x y s v) =
      conv D (f.comp (pair g x y s)) h v +
      conv D (f.comp (signOp g s)) (h.comp (pair g x y s)) v +
      conv D (f.comp ((put g 0 x).comp (signOp g s))) (h.comp (put g s y)) v := by
  have e := LinearMap.congr_fun (pair_cut g x y s) v
  simp only [LinearMap.comp_apply,flags,twice,cross,LinearMap.add_apply] at e
  simp only [conv,LinearMap.comp_apply,e,map_add]
  rw [← LinearMap.comp_apply (TensorProduct.map f h) (TensorProduct.map (pair g x y s) LinearMap.id),
    ← TensorProduct.map_comp,LinearMap.comp_id,
    ← LinearMap.comp_apply (TensorProduct.map f h) (TensorProduct.map (signOp g s) (pair g x y s)),
    ← TensorProduct.map_comp,
    ← LinearMap.comp_apply (TensorProduct.map f h) (TensorProduct.map ((put g 0 x).comp (signOp g s)) (put g s y)),
    ← TensorProduct.map_comp]

#print axioms product
#print axioms conv_pair
end Ordered
end HigherReconstruction.Characteristic.DiagonalBar
