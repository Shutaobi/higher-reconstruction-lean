import HigherReconstruction.DiagonalJointCorrection
import HigherReconstruction.DiagonalJointVertical

/-! # Straightening a cochain whose differential preserves the subcomplex -/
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
theorem project_joint (hb : Form h p b)
    (h₁ : ∀ x, b (F.f x) ∈ LinearMap.range F.f) :
    ∃ a : Op k A, Form g p a ∧ F.Joint a b := by
  let m := L.G.comp (b.comp F.f)
  have sm : Shift g g p m := fun {_ _} hx => L.gradeG (hb.grade (L.gradeF hx))
  refine ⟨Arity.lift g p m,lift_form sm,(L.joint_iff (lift_form sm) hb).mpr ?_⟩
  intro x
  obtain ⟨w,hw⟩ := h₁ x
  have e : m x = w := by
    rw [show m = L.G.comp (b.comp F.f) from rfl,LinearMap.comp_apply,LinearMap.comp_apply,
      ← hw,L.retract]
  rw [← hw,← cogenerator (corestrict (F.f w)),← cogenerator (corestrict (F.f (Arity.lift g p m x))),
    L.letterF,L.letterF,lift_read,e]

include L in
theorem repair : F.Repair := by
  intro p b a hb j
  let P := fun n (d : Op k B) => ∃ x : Op k A, Form g p x ∧
    Fil n (F.error x (b - Y.diff (p-1) d))
  have start : P 0 0 := ⟨0,Submodule.zero_mem (forms k g p),fun _ h => False.elim (by omega)⟩
  have hf : ∀ {d : Op k B}, Form h (p-1) d → Form h p (b - Y.diff (p-1) d) := by
    intro d hd
    have i := Y.diff_form hd
    rw [sub_add_cancel] at i
    exact hb.sub i
  have step : ∀ n x, Form h (p-1) x → P n x →
      ∃ y, Form h (p-1) y ∧ Fil n y ∧ P (n+1) (x+y) := by
    rintro n x hx ⟨u,hu,hf₀⟩
    have j' : F.Joint a (Y.diff p (b - Y.diff (p-1) x)) := by
      rw [map_sub,show Y.diff p (Y.diff (p-1) x)=0 by
        simpa only [sub_add_cancel] using Y.diff_square (p-1) x,sub_zero]
      exact j
    obtain ⟨v,y,hv,hy,fy,hr⟩ := L.repair_step hu (hf hx) hf₀ j'
    refine ⟨y,hy,fy,u+v,Submodule.add_mem (forms k g p) hu hv,?_⟩
    rw [map_add,← sub_sub]
    exact hr
  obtain ⟨z,hz,hlim⟩ := approximate h (p-1) P start step
  have h₁ : ∀ x, (b - Y.diff (p-1) z) (F.f x) ∈ LinearMap.range F.f := by
    intro x
    have hn := every_word_sum_is_short x
    obtain ⟨d,⟨u,_,m⟩,f⟩ := hlim (x.support.sup (fun w => (FreeMonoid.toList w).length) + 1)
    have e := (diff_fil L.shortY f (p-1)).kill (L.shortF hn)
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at e
    refine ⟨u x,?_⟩
    rw [LinearMap.sub_apply,e]
    exact (sub_eq_zero.mp (m.kill hn)).symm
  obtain ⟨x,hx,jx⟩ := L.project_joint (hf hz) h₁
  exact ⟨x,z,hx,hz,jx⟩

#print axioms repair
end Contraction
end BarArrow
end HigherReconstruction.Characteristic
end
