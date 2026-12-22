import HigherReconstruction.DiagonalJointPrimitives

/-! # Acyclicity with the primitive still vanishing on the smaller bar construction -/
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

include L in
theorem vertical : F.Vertical := by
  intro p b hb c j
  let P := fun n (x : Op k B) => F.Joint 0 x ∧ Fil n (b - Y.diff (p-1) x)
  have start : P 0 0 := ⟨fun _ => (map_zero F.f).symm,fun _ h => False.elim (by omega)⟩
  have step : ∀ n x, Form h (p-1) x → P n x →
      ∃ y, Form h (p-1) y ∧ Fil n y ∧ P (n+1) (x+y) := by
    intro n x hx h₁
    have f := Y.diff_form hx
    rw [sub_add_cancel] at f
    have d : Y.diff p (b - Y.diff (p-1) x) = 0 := by
      rw [map_sub,c,show Y.diff p (Y.diff (p-1) x)=0 by
        simpa only [sub_add_cancel] using Y.diff_square (p-1) x,sub_zero]
    have j' := F.joint_sub j (F.joint_diff h₁.1 (p-1))
    rw [map_zero,sub_zero] at j'
    obtain ⟨y,hy,jy,fy,k⟩ := L.kernel_step (hb.sub f) d j' h₁.2
    refine ⟨y,hy,fy,?_,?_⟩
    · intro w
      rw [LinearMap.add_apply,h₁.1 w,jy w,LinearMap.zero_apply,map_zero,zero_add]
    · rw [map_add,← sub_sub]
      exact k
  obtain ⟨z,hz,hf⟩ := approximate h (p-1) P start step
  refine ⟨z,hz,?_,?_⟩
  · intro x
    have hn := every_word_sum_is_short x
    obtain ⟨a,ha,fa⟩ := hf (x.support.sup (fun w => (FreeMonoid.toList w).length) + 1)
    exact (sub_eq_zero.mp (fa.kill (L.shortF hn))).trans (ha.1 x)
  · apply ext_word
    intro w
    obtain ⟨a,ha,fa⟩ := hf (w.length+1)
    have eq := diff_fil L.shortY fa (p-1) w (by omega)
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at eq
    exact eq.trans (sub_eq_zero.mp (ha.2 w (by omega))).symm

#print axioms vertical
end Contraction
end BarArrow
end HigherReconstruction.Characteristic
end
