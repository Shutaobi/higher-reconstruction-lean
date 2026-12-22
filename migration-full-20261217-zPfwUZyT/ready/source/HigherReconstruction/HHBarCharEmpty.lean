import HigherReconstruction.HHBarCharSlot

/-!
# §2.3: the arity-zero projection on full cochains

The empty-tensor value of a coderivation is primitive. Conversely, put
extends each homogeneous primitive by a strict constant, and the
difference is the ordinary marked-block formula on nonempty blocks.
In particular every cochain has counit zero on every tensor, not just
on the empty one.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}

variable {D E : Op k A}

def forms (k : Type*) [Field k] (g : A → ℤ) (p : ℤ) : Submodule k (Op k A) where
  carrier := {D | Form g p D}
  zero_mem' := by
    refine ⟨fun _ => Submodule.zero_mem _,?_⟩
    simp [Relative,TensorProduct.map_zero_left,TensorProduct.map_zero_right]
  add_mem' := by
    intro D E h f
    refine ⟨fun w => Submodule.add_mem _ (h.1 w) (f.1 w),?_⟩
    rw [Relative,LinearMap.comp_add,h.2,f.2,TensorProduct.map_add_left,TensorProduct.map_add_right]
    simp only [LinearMap.add_comp]; abel
  smul_mem' := by
    intro c D h
    refine ⟨fun w => Submodule.smul_mem _ c (h.1 w),?_⟩
    rw [Relative,LinearMap.comp_smul,h.2,TensorProduct.map_smul_left,TensorProduct.map_smul_right,
      ← smul_add,LinearMap.smul_comp]

theorem Form.sub (hd : Form g p D) (he : Form g p E) : Form g p (D-E) :=
  (forms k g p).sub_mem hd he

theorem cogenerator (x : Letters k A) : corestrict (letter x) = x := by
  have h : (corestrict (k:=k) (A:=A)).comp letter = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro a r
    simp only [LinearMap.comp_apply,letter_single,map_smul,corestrict_word,
      Finsupp.smul_single',mul_one,LinearMap.id_apply]
  exact LinearMap.congr_fun h x

theorem primitive_letter {x : Words k A} (h : deconcat x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x) :
    letter (corestrict x) = x := by
  apply sub_eq_zero.mp
  apply primitive_detected
  · rw [map_sub,deconcat_letter,h,TensorProduct.sub_tmul,TensorProduct.tmul_sub]; abel
  · rw [map_sub,cogenerator,sub_self]

theorem Form.empty (h : Form g p D) : letter (corestrict (D 1)) = D 1 := by
  apply primitive_letter
  rw [h.2.apply,deconcat_one,TensorProduct.map_tmul,TensorProduct.map_tmul,
    LinearMap.id_apply,signOp_one]

theorem Form.empty_grade (h : Form g p D) : D 1 ∈ Homogeneous k g p := by
  simpa only [word_nil,show degree g []+p=p by simp [degree]] using h.1 []

theorem put_min (g : A → ℤ) (p : ℤ) (x : Letters k A) (w : List A) :
    put g p x (word w) ∈ AtLeast k A (w.length+1) := by
  induction w with
  | nil => rw [word_nil,put_one]; exact atLeast_letter _
  | cons a w h =>
    rw [put_cons]
    apply Submodule.add_mem
    · rw [Nat.add_comm]
      exact atLeast_mul (atLeast_letter x) (supported_word le_rfl)
    · apply Submodule.smul_mem
      rw [List.length_cons,show w.length+1+1=1+(w.length+1) by omega]
      exact atLeast_mul (show word (k:=k) [a] ∈ AtLeast k A 1 from supported_word le_rfl) h

theorem put_counit (g : A → ℤ) (p : ℤ) (x : Letters k A) (v : Words k A) :
    counit k A (put g p x v) = 0 := by
  have e : (counit k A).toLinearMap.comp (put g p x) = 0 := by
    apply ext_word
    intro w
    change counit k A (put g p x (word w)) = 0
    cases w with
    | nil => rw [word_nil,put_one,counit_letter]
    | cons a w => rw [put_cons,map_add,map_mul,counit_letter,zero_mul,map_smul,map_mul,counit_word]
                  simp
  exact LinearMap.congr_fun e v

theorem put_read (g : A → ℤ) (p : ℤ) (x : Letters k A) (v : Words k A) :
    corestrict (put g p x v) = (counit k A v) • x := by
  have e : corestrict.comp (put g p x) = (counit k A).toLinearMap.smulRight x := by
    apply ext_word
    intro w
    change corestrict (put g p x (word w)) = (counit k A (word w)) • x
    cases w with
    | nil => rw [word_nil,put_one,cogenerator,map_one,one_smul]
    | cons a w =>
      rw [corestrict_atLeast_two (atLeast_mono (put_min g p x (a::w)) (by simp)),
        counit_word,zero_smul]
  exact LinearMap.congr_fun e v

theorem constants_commute (g : A → ℤ) (p q : ℤ) (x y : Letters k A)
    (hx : letter x ∈ Homogeneous k g p) (hy : letter y ∈ Homogeneous k g q) :
    comm p q (put g p x) (put g q y) = 0 := by
  apply ((put_form g p x hx).comm (put_form g q y hy)).2.detect rfl (signOp_one _ _)
  apply LinearMap.ext
  intro v
  rw [comm,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,map_sub,map_smul,put_read,put_read,put_counit,put_counit,
    zero_smul,zero_smul,smul_zero,sub_zero,LinearMap.zero_apply]

theorem id_coal : BarMarked.Coal (LinearMap.id : Op k A) := by
  apply LinearMap.ext
  intro v
  simp [TensorProduct.map_id]

theorem Form.positive (h : Form g p D) (z : D 1 = 0) :
    marked LinearMap.id (signOp g p) (fun w => corestrict (D (word w))) = D :=
  relative_marked id_coal (parity_coal _) h.2 rfl (signOp_one _ _) rfl (parity_counital _) z

theorem Form.counit_zero (h : Form g p D) (v : Words k A) : counit k A (D v) = 0 := by
  let x := corestrict (D 1)
  let C := put g p x
  have hh : Form g p (D-C) := h.sub (put_form g p x (by rw [show x = corestrict (D 1) from rfl,h.empty]; exact h.empty_grade))
  have z : (D-C) 1 = 0 := by
    change D 1 - put g p (corestrict (D 1)) 1 = 0
    rw [put_one,h.empty,sub_self]
  have e : (counit k A).toLinearMap.comp (D-C) = 0 := by
    rw [← hh.positive z]
    apply ext_word
    intro w
    rw [LinearMap.comp_apply,marked_word,map_list_sum]
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hu
    simp only [AlgHom.toLinearMap_apply,markAt,map_mul,counit_letter,mul_zero,zero_mul]
  have t : counit k A ((D-C) v) = 0 := LinearMap.congr_fun e v
  rw [LinearMap.sub_apply,map_sub,show counit k A (C v) = 0 from put_counit _ _ _ _,sub_zero] at t
  exact t

#print axioms Form.empty
#print axioms constants_commute
#print axioms Form.counit_zero
end HigherReconstruction.Characteristic
