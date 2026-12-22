import HigherReconstruction.HHSharpProjective
import HigherReconstruction.HHSharpComponents

/-!
# Linear independence and generation of the augmentation ideal imply exactness

These are statements about ordinary finite right-linear combinations.
The homogeneous lifting and the K-projectivity conditions of a Resolution
are conclusions.
-/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

open DGSide
namespace Cells
variable (C : Cells P I)

def scalar (e : R →ₐ[k] k) : RightAct k R k where
  act := (LinearMap.mul k k).comp e.toLinearMap
  one x := by change e 1 * x = x;rw [map_one,one_mul]
  mul a b x := by change e (a*b) * x = e b * (e a * x);rw [map_mul,mul_comm (e a),mul_assoc]

def ε : (Option I →₀ Q) →ₗ[k] k :=
  (C.residue.comp P.π).toLinearMap.comp (Finsupp.lapply none)

theorem ε_apply (x : Option I →₀ Q) : C.ε x = C.residue (P.π (x none)) := rfl

theorem ε_grade : C.dg.GrMap (concentrated P (scalar C.residue)) 0 C.ε := by
  constructor
  · intro x q
    change C.residue (P.π (x none * q)) = C.residue (P.π q) * C.residue (P.π (x none))
    rw [map_mul,map_mul,mul_comm]
  · intro j x hx
    change C.ε x ∈ if j+0 = 0 then (⊤ : Submodule k k) else ⊥
    by_cases e : j = 0
    · rw [e,zero_add,if_pos rfl];trivial
    rw [add_zero,if_neg e,Submodule.mem_bot,ε_apply]
    have h : x none ∈ P.weight (j - C.w none) := hx none
    rw [w,sub_zero] at h
    rw [P.proj_weight e h,map_zero]

theorem ε_chain (x : Option I →₀ Q) : C.ε (C.δ x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h g => rw [map_add,map_add,h,g,add_zero]
  | single j a =>
    rw [δ_single,ε_apply,Finsupp.single_eq_same,map_mul,map_mul]
    cases j with
    | none => rw [b,map_zero,map_zero,zero_mul]
    | some i => rw [b,C.aug,zero_mul]

theorem ε_onto (c : k) :
    ∃ x ∈ C.dg.weight 0, C.dg.δ x = 0 ∧ C.ε x = c := by
  let e : Option I →₀ Q := Finsupp.single none 1
  refine ⟨c • e,Submodule.smul_mem _ _ (Free.gen_mem P C.w none),?_,?_⟩
  · change C.δ (c • e) = 0
    rw [map_smul,δ_apply,attach_none,Finsupp.single_zero,smul_zero]
  · rw [map_smul,ε_apply,Finsupp.single_eq_same,map_one,map_one,smul_eq_mul,mul_one]

structure Exact : Prop where
  independent : ∀ x, C.attach x = 0 → ∀ i, x (some i) = 0
  generate : ∀ q, C.residue (P.π q) = 0 → ∃ x, C.attach x = q

theorem reflect_all (H : C.Exact) (x : Option I →₀ Q) (hx : C.δ x = 0)
    (he : C.ε x = 0) : ∃ y, C.δ y = x := by
  rw [δ_apply,Finsupp.single_eq_zero] at hx
  obtain ⟨z,hz⟩ := H.generate (x none) he
  refine ⟨z,?_⟩
  rw [δ_apply,hz]
  apply Finsupp.ext
  rintro (_|i)
  · exact Finsupp.single_eq_same
  · rw [Finsupp.single_eq_of_ne (by simp),H.independent x hx i]

theorem reflect (H : C.Exact) (i : ℤ) (x : Option I →₀ Q) (g : x ∈ C.dg.weight i)
    (hx : C.δ x = 0) (he : C.ε x = 0) :
    ∃ y ∈ C.dg.weight (i-1), C.δ y = x := by
  letI : DirectSum.Decomposition C.dg.weight := (Free.internal P C.w).chooseDecomposition
  obtain ⟨z,hz⟩ := C.reflect_all H x hx he
  refine ⟨At.part C.dg.weight (i-1) z,At.part_mem _ _ _,?_⟩
  rw [At.part_map C.dg.weight C.dg.weight C.δ 1 C.dg.δ_grade,sub_add_cancel,hz,At.part_hit _ g]

def resolution (H : C.Exact) : Resolution P (scalar C.residue) where
  X := Option I →₀ Q
  dg := C.dg
  spans := Free.spans P C.w
  projective := C.projective
  ε := C.ε
  homogeneous := C.ε_grade
  chain := C.ε_chain
  lift := C.ε_onto
  reflect := C.reflect H

end Cells

end HigherReconstruction.HHSharp
