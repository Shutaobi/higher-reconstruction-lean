import HigherReconstruction.DiagonalStrictProject
import HigherReconstruction.DiagonalKunnethProjection

/-!
A graded inner inverse for the differential modulo the included algebra.
The unbounded grading causes no analytic or convergence issue: individual letters
are finitely supported; the degree −1 part of the inverse suffices.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
open DiagonalBar
open BarArrow
variable {D : RawDG k g} {E : RawDG k h} {n : ℕ}
namespace StrictDG
variable (f : StrictDG D E)

def RelativeExact (f : StrictDG D E) : Prop :=
  ∀ {p : ℤ} {x}, Grade h p x → E.d x ∈ LinearMap.range f.f →
    x ∈ LinearMap.range f.f ⊔ LinearMap.range E.d

structure Inverse (f : StrictDG D E) where
  R : L k B →ₗ[k] L k B
  grade : ∀ {p} {x}, Grade h p x → Grade h (p-1) (R x)
  vanish : ∀ x, R (f.f x) = 0
  inner : ∀ x, E.d x - E.d (R (E.d x)) ∈ LinearMap.range f.f

theorem exists_inverse : Nonempty f.Inverse := by
  let U := LinearMap.range f.f
  let π := U.mkQ
  obtain ⟨j,hj⟩ := DiagonalTensor.innerInverse (π.comp E.d)
  let s := j.comp π
  let r := component h h (-1) s
  have inv : ∀ x, E.d x - E.d (s (E.d x)) ∈ U := by
    intro x
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change π (E.d x - E.d (s (E.d x))) = 0
    rw [map_sub,sub_eq_zero]
    exact (hj x).symm
  refine ⟨⟨r,?_,?_,?_⟩⟩
  · intro p x hx
    change Grade h (p-1) (component h h (-1) s x)
    rw [component_apply _ _ _ hx,sub_eq_add_neg]
    exact cut_grade _ _ _
  · intro x
    induction x using letter_ind with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb,add_zero]
    | smul c i ih => simp only [map_smul,ih,smul_zero]
    | basis i =>
      have e : π (f.f (letter₀ k i)) = 0 :=
        (Submodule.Quotient.mk_eq_zero U).mpr ⟨_,rfl⟩
      unfold r
      rw [component_apply _ _ _ (f.grade (atom_grade g i))]
      unfold s
      rw [LinearMap.comp_apply,e,map_zero,map_zero]
  · intro x
    induction x using letter_ind with
    | zero => simp
    | add a b ha hb =>
      rw [map_add,map_add,map_add,add_sub_add_comm]
      exact U.add_mem ha hb
    | smul c i ih =>
      simp only [map_smul,← smul_sub]
      exact U.smul_mem _ ih
    | basis i =>
      have hx := graded_d E (atom_grade (k:=k) h i)
      have he := f.cut_range (inv (letter₀ k i)) (h i + 1)
      rw [map_sub,cut_fixed hx,cut_natural E.d 1 (graded_d E)] at he
      unfold r
      rw [component_apply _ _ _ hx,show h i+1 + -1 = h i by omega]
      exact he

#print axioms exists_inverse
end StrictDG
end HigherReconstruction.Characteristic
end
