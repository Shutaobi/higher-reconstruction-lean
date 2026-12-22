import HigherReconstruction.HHBarCharSpliceMono

/-! The internal term on a monochromatic path is exactly b
acting on its tensor; the shear term vanishes in every arity. -/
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

theorem tail_mono {i : Bool} {x : L k A × Bool} {w : Prism.Path k A}
    (h : Prism.Mono i (x::w)) : Prism.Mono i w :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem head_mono {i : Bool} {w : Prism.Path k A} (a : L k A)
    (h : Prism.Mono i w) : Prism.Mono i ((a,i)::w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · rfl
  · exact h x hx

theorem stop_mono {i : Bool} {w : Prism.Path k A} (h : Prism.Mono i w) : stop i w = i := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases x with ⟨a,j⟩
    have hj : j = i := h _ List.mem_cons_self
    subst j
    exact ih (tail_mono h)

theorem monochrome_inside (W : Prism.Odd D) (s i : Bool) (w : Prism.Path k A)
    (h : Prism.Mono i w) (f : Prism.Path k A → L k A) (B : Co k A)
    (e : ∀ u, Prism.Mono i u → f u = B (tensor u)) :
    inside W s i f w = if s then 0 else B (D.b (tensor w)) := by
  induction w generalizing f B with
  | nil =>
    rw [inside,show tensor (k:=k) (A:=A) [] = 1 by rfl,D.b_zero,map_zero,ite_self]
  | cons x w ih =>
    rcases x with ⟨a,j⟩
    have hj : j = i := h _ List.mem_cons_self
    subst j
    have hw := tail_mono h
    have q := ih hw (fun v => f ((parityX g a,i)::v))
      (B.comp (BarMarked.leftMul (letter (parityX g a))))
      (fun v hv => e _ (head_mono _ hv))
    rw [inside_cons,e _ (head_mono _ hw),q,tensor_cons,tensor_cons]
    cases s with
    | true =>
      simp only [↓reduceIte,W.shear_same,map_zero,zero_mul,neg_zero,add_zero]
    | false =>
      have j : ∀ v : Prism.Path k A, Prism.Mono i v →
          (match v with
          | [] => (0 : L k A)
          | (b,l)::u => f ((D.mul (parityX g a) b,l)::u)) =
            B (left D (parityX g a) (tensor v)) := by
        intro v hv
        rcases v with _|⟨⟨b,l⟩,v⟩
        · change 0 = B (left D _ 1); rw [left_one,map_zero]
        · have hl : l = i := hv _ List.mem_cons_self
          subst l
          change f ((D.mul (parityX g a) b,i)::v) = _
          rw [e _ (head_mono _ (tail_mono hv)),tensor_cons,tensor_cons,left_apply]
      simp only [Bool.false_eq_true,↓reduceIte]
      trans -B (letter (D.d a)*tensor w) + B (left D (parityX g a) (tensor w)) +
        B (letter (parityX g a) * D.b (tensor w))
      · refine congrArg₂ (·+·) (congrArg₂ (·+·) rfl ?_) rfl
        have hj := j w hw
        rcases w with _|⟨⟨b,l⟩,v⟩ <;> exact hj
      · rw [b_first,parityX,left_neg,map_neg,map_neg,neg_mul,map_neg,map_sub,map_sub,map_neg]
        abel

#print axioms monochrome_inside
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
