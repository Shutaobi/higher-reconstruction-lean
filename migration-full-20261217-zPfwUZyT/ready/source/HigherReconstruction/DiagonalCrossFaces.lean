import HigherReconstruction.DiagonalCrossHom
import HigherReconstruction.HHBarCharSpliceClosure

/-! # The one-switch faces in the full two-object bar construction -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 800000

namespace Crossing
variable {D : RawDG k g} {W : Prism.Odd D} {E : StrictUnit D} {t : k}
open Prism Splice
namespace Two
variable (f : Prism.Family k A)

def mixed : Co k A := Splice.restrict (fun _ => f true) false

theorem mixed_read (w : Path k A) (h : Prism.Mono false w) :
    ev f true w = mixed f (tensor w) :=
  restrict_ev (fun _ => f true) false w h

theorem mixed_back (D : RawDG k g) (w : Path k A) (h : Prism.Mono false w) :
    Prism.back D f true w = tail D (mixed f) (tensor w) := by
  have e (v : Path k A) (a : L k A × Bool) :
      Prism.back D f true (v++[a]) = D.mul (θ g 1 (ev f true v)) a.1 := by
    cases v with
    | nil => rfl
    | cons x v =>
      rw [List.cons_append,Prism.back,List.dropLast_cons_of_ne_nil (by simp)]
      simp
  cases w using List.reverseRecOn with
  | nil => rw [Prism.back,show tensor (k:=k) (A:=A) [] = 1 by rfl,tail,last_one]
  | append_singleton w a =>
    have hw : Prism.Mono false w := fun b hb => h b (List.mem_append_left _ hb)
    have q : tensor (w++[a]) = tensor w * letter a.1 := by simp [tensor]
    rw [e,q,tail_last,mixed_read _ w hw]

theorem mixed_inside (W : Prism.Odd D) (a : L k A) (w : Path k A) (h : Prism.Mono false w) :
    inside W false true (ev f true) ((a,false)::w) =
      mixed f (D.b (letter a * tensor w)) := by
  have r : inside W false true (ev f true) ((a,false)::w) =
      inside W false false (ev f true) ((a,false)::w) := by
    simp only [inside_cons,Bool.false_eq_true,↓reduceIte]
  rw [r,monochrome_inside W false false _ (head_mono a h) _ (mixed f) (mixed_read f),
    if_neg (by decide),tensor_cons]

theorem mixed_shift (W : Prism.Odd D) (a : L k A) (w : Path k A) (h : Prism.Mono false w) :
    shifted W (-1) f true ((a,false)::w) =
      D.mul W.x (mixed f (letter a * tensor w)) +
      mixed f (left D W.x (letter a * tensor w)) := by
  have q := monochrome_inside W true false w h (fun v => ev f true ((parityX g a,false)::v))
    ((mixed f).comp (BarMarked.leftMul (letter (parityX g a))))
    (fun u hu => mixed_read f _ (head_mono _ hu))
  rw [shifted,stop,stop_mono h,W.shear_forward,inside_cons,q,
    mixed_read f _ (head_mono a h),neg_add_cancel,sign_zero,one_smul]
  simp only [↓reduceIte,W.shear_forward,add_zero,sub_neg_eq_add]
  rw [mixed_read _ _ (head_mono _ h),tensor_cons,tensor_cons,left_apply]

#print axioms mixed_read
#print axioms mixed_back
#print axioms mixed_inside
#print axioms mixed_shift
end Two
end Crossing
end HigherReconstruction.Characteristic.DiagonalBar
end
