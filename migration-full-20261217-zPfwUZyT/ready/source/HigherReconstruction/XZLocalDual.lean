import HigherReconstruction.XZBarSection
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Local ring and nilpotent reduction for the explicit Yoneda product

The target is mathlib's trivial square-zero extension, not the
componentwise product ring on the pair of modules. We keep the actual
cohomology quotient and its existing addition intact.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture
open PowerSeries
universe u
variable {k : Type u} [Field k]

abbrev Dual (k : Type u) [Field k] := TrivSqZeroExt (PowerSeries k) (PowerSeries k)

def asDual (k : Type u) [Field k] : (PowerSeries k × PowerSeries k) ≃ₗ[k] Dual k where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem asDual_product (a b c d : PowerSeries k) :
    asDual k (a*c,a*d+b*c) = asDual k (a,b) * asDual k (c,d) := by
  apply TrivSqZeroExt.ext
  · rfl
  · rw [TrivSqZeroExt.snd_mul,op_smul_eq_mul]; rfl

def dualEquiv (k : Type u) [Field k] : AbsoluteH0 k ≃ₗ[k] Dual k :=
  (absoluteH0Equiv k).trans (asDual k)

theorem dualEquiv_apply (f : AbsoluteH0 k) : dualEquiv k f = asDual k (absoluteH0Equiv k f) := rfl

theorem dual_product (g f : AbsoluteH0 k) :
    dualEquiv k (yoneda g f) = dualEquiv k g * dualEquiv k f := by
  simp only [dualEquiv_apply,yoneda_coordinates,asDual_product]

theorem comparison_inl (c : RelativeH0 k) :
    dualEquiv k (compareH0 (k := k) c) = TrivSqZeroExt.inl (relativeH0Equiv k c) := by
  rw [dualEquiv_apply,compare_coordinates]; rfl

def reduceDual : Dual k →+* PowerSeries k where
  toFun := TrivSqZeroExt.fst
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

theorem reduce_surjective : Function.Surjective (reduceDual (k := k)) := by
  intro a; exact ⟨TrivSqZeroExt.inl a,rfl⟩

theorem dual_second {f : Dual k} (hf : reduceDual f = 0) : f = TrivSqZeroExt.inr f.snd :=
  TrivSqZeroExt.ext hf rfl

theorem reduce_kernel_sq {f g : Dual k} (hf : f ∈ RingHom.ker reduceDual)
    (hg : g ∈ RingHom.ker reduceDual) : f*g = 0 := by
  rw [dual_second (RingHom.mem_ker.mp hf),dual_second (RingHom.mem_ker.mp hg),
    TrivSqZeroExt.inr_mul_inr]

theorem dual_nil (f : Dual k) : IsNilpotent f ↔ f ∈ RingHom.ker reduceDual := by
  constructor
  · rintro ⟨n,h⟩
    have hh := congrArg (reduceDual (k := k)) h
    rw [map_pow,map_zero] at hh
    exact RingHom.mem_ker.mpr (pow_eq_zero hh)
  · intro hf; exact ⟨2, by rw [pow_two]; exact reduce_kernel_sq hf hf⟩

theorem dual_unit (f : Dual k) : IsUnit f ↔ constantCoeff (reduceDual f) ≠ 0 := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  have h : IsUnit f.fst ↔ IsUnit (constantCoeff f.fst) := MvPowerSeries.isUnit_iff_constantCoeff
  rw [h,isUnit_iff_ne_zero]; rfl

theorem dual_local (k : Type u) [Field k] : IsLocalRing (Dual k) := by
  constructor
  intro a b hab
  rw [dual_unit,dual_unit]
  have h := congrArg (fun f : Dual k => constantCoeff (reduceDual f)) hab
  simp only [map_add,map_one] at h
  by_cases ha : constantCoeff (reduceDual a) = 0
  · right; rw [ha,zero_add] at h; rw [h]; exact one_ne_zero
  · exact Or.inl ha

abbrev Reduced (k : Type u) [Field k] := Dual k ⧸ RingHom.ker (reduceDual (k := k))

def reducedEquiv (k : Type u) [Field k] : Reduced k ≃+* PowerSeries k :=
  RingHom.quotientKerEquivOfSurjective (reduce_surjective (k := k))

#print axioms dual_product
#print axioms comparison_inl
#print axioms reduce_kernel_sq
#print axioms dual_nil
#print axioms dual_local
#print axioms reducedEquiv
end HigherReconstruction.AbsoluteFixture
