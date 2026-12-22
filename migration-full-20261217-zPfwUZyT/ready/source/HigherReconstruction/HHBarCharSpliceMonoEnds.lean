import HigherReconstruction.HHBarCharSpliceMonoFace

/-! The endpoint terms on the monochrome are the two actual
convolutions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Splice
open Prism
variable {D : RawDG k g} {W : Prism.Odd D}
set_option maxHeartbeats 850000


theorem mono_front (D : RawDG k g) (p : ℤ) (F : Prism.Family k A) (i : Bool)
    (w : Prism.Path k A) (h : Prism.Mono i w) :
    Prism.front D p F w =
      conv D ((θ g (p+1)).comp corestrict) (restrict F i) (tensor w) := by
  cases w with
  | nil => rw [Prism.front,show tensor (k:=k) (A:=A) [] = 1 by rfl,conv_one,
      LinearMap.comp_apply,core_one,map_zero,map_zero,LinearMap.zero_apply]
  | cons x w =>
    rcases x with ⟨a,j⟩
    have e : j = i := h _ List.mem_cons_self
    subst j
    rw [Prism.front,tensor_cons,conv_first,restrict_ev _ _ _ (tail_mono h)]

theorem mono_back (D : RawDG k g) (F : Prism.Family k A) (i : Bool)
    (w : Prism.Path k A) (h : Prism.Mono i w) :
    Prism.back D F i w =
      conv D ((θ g 1).comp (restrict F i)) corestrict (tensor w) := by
  have e (v : Prism.Path k A) (a : L k A × Bool) :
      Prism.back D F i (v++[a]) = D.mul (θ g 1 (ev F i v)) a.1 := by
    cases v with
    | nil => rfl
    | cons x v =>
      rw [List.cons_append,Prism.back,List.dropLast_cons_of_ne_nil (by simp)]
      simp
  cases w using List.reverseRecOn with
  | nil => rw [Prism.back,show tensor (k:=k) (A:=A) [] = 1 by rfl,conv_one,core_one,map_zero]
  | append_singleton w a =>
    have hw : Prism.Mono i w := fun b hb => h b (List.mem_append_left _ hb)
    have q : tensor (w++[a]) = tensor w * letter a.1 := by simp [tensor]
    rw [e,q,conv_last,LinearMap.comp_apply,restrict_ev F i w hw]

theorem mono_shift (W : Prism.Odd D) (p : ℤ) (F : Prism.Family k A) (i : Bool)
    (w : Prism.Path k A) (h : Prism.Mono i w) : shifted W p F i w = 0 := by
  rw [shifted,stop_mono h,W.shear_same,monochrome_inside W true i w h
      (ev F i) (restrict F i) (restrict_ev F i),if_pos rfl,smul_zero,sub_zero]

#print axioms mono_shift
#print axioms mono_front
#print axioms mono_back
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
