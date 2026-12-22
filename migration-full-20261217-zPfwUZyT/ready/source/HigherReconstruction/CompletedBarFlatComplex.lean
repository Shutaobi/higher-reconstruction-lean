import HigherReconstruction.CompletedBarProductTensor
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Tensoring the bounded-above acyclic flat complex of §6.1

The short exact sequence arguments use genuine mathlib tensor maps,
exactness, and flat modules. We derive the needed purity and flat
kernel facts using a free cover. Then the cycles of a nonpositive
acyclic complex are flat by descending induction.
-/

noncomputable section

namespace HigherReconstruction.CompletedBarFlatComplex

open LinearMap
open scoped TensorProduct

variable {R : Type*} [CommRing R]

theorem tensor_interchange {X Y K F : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup K] [AddCommGroup F]
    [Module R X] [Module R Y] [Module R K] [Module R F]
    (f : X →ₗ[R] Y) (g : K →ₗ[R] F) (z : X ⊗[R] K) :
    g.lTensor Y (f.rTensor K z) = f.rTensor F (g.lTensor X z) := by
  rw [← LinearMap.comp_apply,← LinearMap.comp_apply,
    LinearMap.lTensor_comp_rTensor,LinearMap.rTensor_comp_lTensor]

section Exact

variable {K F G : Type*} [AddCommGroup K] [AddCommGroup F] [AddCommGroup G]
  [Module R K] [Module R F] [Module R G]

/-- When the quotient is flat, tensoring a short exact sequence with
an arbitrary module preserves injectivity on the left. A free cover
of the tensoring module supplies the chase; no Tor hypothesis needed. -/
theorem tensor_left_inj_of_flat_quotient
    (i : K →ₗ[R] F) (p : F →ₗ[R] G)
    (hi : Function.Injective i) (he : Function.Exact i p)
    (hp : Function.Surjective p) [Module.Flat R G]
    (A : Type*) [AddCommGroup A] [Module R A] :
    Function.Injective (i.lTensor A) := by
  let E := A →₀ R
  let q : E →ₗ[R] A := Finsupp.linearCombination R id
  have hq : Function.Surjective q := fun a => ⟨Finsupp.single a 1, (Finsupp.linearCombination_single R (v:=fun a : A => a) 1 a).trans (one_smul R a)⟩
  let J := LinearMap.ker q
  let j : J →ₗ[R] E := (LinearMap.ker q).subtype
  have hj : Function.Injective j := Subtype.val_injective
  have hrow : Function.Exact j q := LinearMap.exact_subtype_ker_map q
  have hjG : Function.Injective (j.rTensor G) :=
    Module.Flat.rTensor_preserves_injective_linearMap j hj
  have hiE : Function.Injective (i.lTensor E) :=
    Module.Flat.lTensor_preserves_injective_linearMap i hi
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := q.rTensor_surjective K hq x
  rw [tensor_interchange] at hx
  obtain ⟨z,hz⟩ := (rTensor_exact F hrow hq _).mp hx
  have hz' : p.lTensor J z = 0 := by
    apply hjG
    rw [← tensor_interchange, hz, map_zero]
    exact (lTensor_exact E he hp).apply_apply_eq_zero y
  obtain ⟨w,hw⟩ := (lTensor_exact J he hp _).mp hz'
  have hwy : j.rTensor K w = y := by
    apply hiE
    rw [tensor_interchange,hw,hz]
  rw [← hwy]
  exact (rTensor_exact K hrow hq).apply_apply_eq_zero w

/-- A flat module surjecting onto a flat module has flat kernel.
This is proved with the *actual* ideal criterion, using the left
tensor injectivity just established. -/
theorem flat_left_of_flat_mid_quotient
    (i : K →ₗ[R] F) (p : F →ₗ[R] G)
    (hi : Function.Injective i) (he : Function.Exact i p)
    (hp : Function.Surjective p) [Module.Flat R F] [Module.Flat R G] :
    Module.Flat R K := by
  apply Module.Flat.iff_rTensor_injective'.mpr
  intro J
  have hiJ := tensor_left_inj_of_flat_quotient i p hi he hp (J : Type _)
  have hjF := Module.Flat.rTensor_preserves_injective_linearMap (M:=F) J.subtype
    J.subtype_injective
  intro x y hz
  apply hiJ
  apply hjF
  rw [← tensor_interchange, ← tensor_interchange, hz]

theorem flat_kernel_of_flat_quotient (p : F →ₗ[R] G)
    (hp : Function.Surjective p) [Module.Flat R F] [Module.Flat R G] :
    Module.Flat R (LinearMap.ker p) :=
  flat_left_of_flat_mid_quotient (LinearMap.ker p).subtype p
    (LinearMap.ker p).subtype_injective (LinearMap.exact_subtype_ker_map p) hp

end Exact


section Complex

universe v

variable (C : ℕ → Type v) [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
variable (d : ∀ n : ℕ, C (n+1) →ₗ[R] C n)

/-- A nonpositive complex is graded by n = minus the cohomological
degree. Surjectivity at n=0 is the exactness condition in top degree;
the equations d²=0 follow from the exact pairs. -/
structure Acyclic : Prop where
  top : Function.Surjective (d 0)
  step : ∀ n, Function.Exact (d (n+1)) (d n)

def Z : ℕ → Type v
  | 0 => C 0
  | n+1 => LinearMap.ker (d n)

instance zAdd (n : ℕ) : AddCommGroup (Z C d n) := by
  cases n <;> unfold Z <;> infer_instance

instance zMod (n : ℕ) : Module R (Z C d n) := by
  cases n <;> unfold Z <;> infer_instance

/-- Actual inclusion of cycles. At the top it is the identity. -/
def incl : ∀ n, Z C d n →ₗ[R] C n
  | 0 => LinearMap.id
  | n+1 => (LinearMap.ker (d n)).subtype

theorem incl_injective (n : ℕ) : Function.Injective (incl C d n) := by
  cases n
  · exact Function.injective_id
  · exact Subtype.val_injective

/-- Actual differential with codomain restricted to cycles. -/
def out (exactness : Acyclic C d) : ∀ n, C (n+1) →ₗ[R] Z C d n
  | 0 => d 0
  | n+1 => LinearMap.codRestrict _ (d (n+1)) (fun x => (exactness.step n).apply_apply_eq_zero x)

theorem factor (h : Acyclic C d) (n : ℕ) :
    (incl C d n).comp (out C d h n) = d n := by
  cases n <;> rfl

theorem out_surjective (h : Acyclic C d) (n : ℕ) : Function.Surjective (out C d h n) := by
  cases n with
  | zero => exact h.top
  | succ n =>
    intro z
    obtain ⟨x,hx⟩ := (h.step n z.val).mp z.property
    exact ⟨x, Subtype.ext hx⟩

/-- 0 → Z⁻ⁿ⁻¹ → C⁻ⁿ⁻¹ → Z⁻ⁿ → 0, with exactness derived from
the displayed differential factorization. -/
theorem exact_cycle (h : Acyclic C d) (n : ℕ) :
    Function.Exact (incl C d (n+1)) (out C d h n) := by
  intro x
  constructor
  · intro hx
    have e := DFunLike.congr_fun (factor C d h n) x
    rw [LinearMap.comp_apply,hx,map_zero] at e
    exact ⟨⟨x,e.symm⟩,rfl⟩
  · rintro ⟨z,rfl⟩
    apply (incl_injective C d n)
    rw [map_zero]
    exact (DFunLike.congr_fun (factor C d h n) ((incl C d (n+1)) z)).trans z.property

theorem cycles_flat (h : Acyclic C d) (terms : ∀ n, Module.Flat R (C n)) :
    ∀ n, Module.Flat R (Z C d n) := by
  intro n
  induction n with
  | zero => exact terms 0
  | succ n ih =>
    letI : Module.Flat R (C (n+1)) := terms _
    letI : Module.Flat R (Z C d n) := ih
    exact flat_left_of_flat_mid_quotient (incl C d (n+1)) (out C d h n)
      (incl_injective C d (n+1)) (exact_cycle C d h n) (out_surjective C d h n)

theorem tensor_incl_inj (h : Acyclic C d) (terms : ∀ n, Module.Flat R (C n))
    (W : Type*) [AddCommGroup W] [Module R W] (n : ℕ) :
    Function.Injective ((incl C d n).rTensor W) := by
  cases n with
  | zero =>
    change Function.Injective ((LinearMap.id : C 0 →ₗ[R] C 0).rTensor W)
    simpa using (Function.injective_id : Function.Injective (id : C 0 ⊗[R] W → C 0 ⊗[R] W))
  | succ n =>
    letI : Module.Flat R (Z C d n) := cycles_flat C d h terms n
    exact ((incl C d (n+1)).lTensor_inj_iff_rTensor_inj W).mp
      (tensor_left_inj_of_flat_quotient (incl C d (n+1)) (out C d h n)
        (incl_injective C d (n+1)) (exact_cycle C d h n) (out_surjective C d h n) W)

/-- An acyclic bounded-above complex of flat modules stays acyclic
under termwise tensor with any ordinary module. Reindex the upper
bound to degree zero for the general bounded-above case. -/
theorem tensor_acyclic (h : Acyclic C d) (terms : ∀ n, Module.Flat R (C n))
    (W : Type*) [AddCommGroup W] [Module R W] :
    Acyclic (fun n => C n ⊗[R] W) (fun n => (d n).rTensor W) := by
  refine ⟨(d 0).rTensor_surjective W h.top, ?_⟩
  intro n z
  have hi := tensor_incl_inj C d h terms W n
  have hfactor (n : ℕ) :
      ((incl C d n).rTensor W).comp ((out C d h n).rTensor W) = (d n).rTensor W := by
    rw [← LinearMap.rTensor_comp,factor]
  have he := rTensor_exact W (exact_cycle C d h n) (out_surjective C d h n)
  constructor
  · intro hz
    have h' := DFunLike.congr_fun (hfactor n) z
    rw [LinearMap.comp_apply,hz,← map_zero ((incl C d n).rTensor W)] at h'
    obtain ⟨x,hx⟩ := (he z).mp (hi h')
    obtain ⟨y,hy⟩ := (out C d h (n+1)).rTensor_surjective W (out_surjective C d h (n+1)) x
    refine ⟨y,?_⟩
    rw [← hfactor,LinearMap.comp_apply,hy,hx]
  · rintro ⟨y,rfl⟩
    rw [← hfactor (n+1),LinearMap.comp_apply,← hfactor n,LinearMap.comp_apply,
      he.apply_apply_eq_zero,map_zero]

end Complex


#print axioms tensor_interchange
#print axioms tensor_left_inj_of_flat_quotient
#print axioms flat_left_of_flat_mid_quotient
#print axioms flat_kernel_of_flat_quotient
#print axioms exact_cycle
#print axioms cycles_flat
#print axioms tensor_incl_inj
#print axioms tensor_acyclic

end HigherReconstruction.CompletedBarFlatComplex
