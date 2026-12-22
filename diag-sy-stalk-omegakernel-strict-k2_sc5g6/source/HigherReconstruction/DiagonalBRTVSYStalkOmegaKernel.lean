import HigherReconstruction.DiagonalBRTVSYStalkOmegaBack

/-!
# The kernel identification and actual one-stage R action
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaKernel

open scoped TensorProduct
universe u
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
variable (W : Type u) [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W]

abbrev Kernel := (LinearMap.ker (mu k R W)).restrictScalars k

private theorem back_in_kernel (y : ReducedTensor k R W) : back k R W y ∈ Kernel k R W := by
  have hz : ((mu k R W).restrictScalars k).comp (back k R W) = 0 := by
    refine TensorProduct.ext' (M:=Reduced k R) (N:=W) ?_
    intro b x
    obtain ⟨r, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective b
    change mu k R W (back k R W (letter k r ⊗ₜ[k] x)) = 0
    simp only [back_tmul, map_sub, mu_tmul, one_smul, sub_self]
  apply (Submodule.restrictScalars_mem k _ _).mpr
  apply LinearMap.mem_ker.mpr
  exact LinearMap.congr_fun hz y

def encode : ReducedTensor k R W →ₗ[k] Kernel k R W :=
  (back k R W).codRestrict (Kernel k R W) (back_in_kernel k R W)

def decode : Kernel k R W →ₗ[k] ReducedTensor k R W :=
  (reduction k R W).comp (Kernel k R W).subtype

private theorem letter_one : letter k (1 : R) = 0 :=
  (Submodule.Quotient.mk_eq_zero (LinearMap.range (Algebra.linearMap k R))).mpr
    (LinearMap.mem_range.mpr ⟨(1 : k), map_one (algebraMap k R)⟩)

theorem decode_encode : (decode k R W).comp (encode k R W) = LinearMap.id := by
  refine TensorProduct.ext' (M:=Reduced k R) (N:=W) ?_
  intro b x
  obtain ⟨r, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective b
  change reduction k R W (back k R W (letter k r ⊗ₜ[k] x)) = letter k r ⊗ₜ[k] x
  simp only [back_tmul, map_sub, reduction_tmul, letter_one, TensorProduct.zero_tmul, sub_zero]

private theorem kernel_zero (z : Kernel k R W) : mu k R W z.val = 0 :=
  LinearMap.mem_ker.mp ((Submodule.restrictScalars_mem k _ _).mp z.property)

theorem encode_decode : (encode k R W).comp (decode k R W) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change back k R W (reduction k R W z.val) = z.val
  have h := LinearMap.congr_fun (back_reduction k R W) z.val
  change back k R W (reduction k R W z.val) = z.val - unitLift k R W (mu k R W z.val) at h
  simpa only [kernel_zero k R W z, map_zero, sub_zero] using h

/-- The chosen source-real identification of the reduced tensor with
the underlying k-space of ker μ. -/
def equivalence : ReducedTensor k R W ≃ₗ[k] Kernel k R W :=
  LinearEquiv.ofLinear (encode k R W) (decode k R W)
    (encode_decode k R W) (decode_encode k R W)

def kernelScale (r : R) (z : Kernel k R W) : Kernel k R W :=
  ⟨r • z.val, (Submodule.restrictScalars_mem k _ _).mpr (LinearMap.mem_ker.mpr (by
    rw [(mu k R W).map_smul r z.val, kernel_zero k R W z, smul_zero]))⟩

def twisted (r : R) (x : ReducedTensor k R W) : ReducedTensor k R W :=
  (equivalence k R W).symm (kernelScale k R W r (equivalence k R W x))

theorem twisted_image (r : R) (x : ReducedTensor k R W) :
    back k R W (twisted k R W r x) = r • back k R W x :=
  congrArg Subtype.val ((equivalence k R W).apply_symm_apply
    (kernelScale k R W r (equivalence k R W x)))

private theorem back_inj : Function.Injective (back k R W) := by
  intro x y h
  apply (equivalence k R W).injective
  exact Subtype.ext h

/-- Equip the existing reduced carrier with the transported R action,
without changing its additive structure. -/
def transportedModule : Module R (ReducedTensor k R W) := by
  letI : SMul R (ReducedTensor k R W) := ⟨twisted k R W⟩
  exact Function.Injective.module R (back k R W).toAddMonoidHom
    (back_inj k R W) (twisted_image k R W)

/-- The actual twisted action (8.1) on all represented pure generators. -/
theorem twisted_tmul (r a : R) (x : W) :
    twisted k R W r (letter k a ⊗ₜ[k] x) =
      letter k (r*a) ⊗ₜ[k] x - letter k r ⊗ₜ[k] (a • x) := by
  change reduction k R W (r • back k R W (letter k a ⊗ₜ[k] x)) = _
  rw [back_tmul, smul_sub]
  change reduction k R W ((r*a) ⊗ₜ[k] x - (r*1) ⊗ₜ[k] (a • x)) = _
  simp only [map_sub, reduction_tmul, mul_one]

section Actual

local instance stalkR (M : Coh R) : Module R (stage k M 0) :=
  inferInstanceAs (Module R M.M)

local instance stalkTower (M : Coh R) : IsScalarTower k R (stage k M 0) where
  smul_assoc c r x := by
    change (c • r) • (show M.M from x) =
      (algebraMap k R c) • (r • (show M.M from x))
    rw [Algebra.smul_def, mul_smul]

/-- The same stage-one carrier as the compiled finite-stalk transition,
not a newly chosen probe. -/
def actualEquivalence (M : Coh R) : stage k M 1 ≃ₗ[k] Kernel k R (stage k M 0) :=
  equivalence k R (stage k M 0)

def actualModule (M : Coh R) : Module R (stage k M 1) :=
  transportedModule k R (stage k M 0)

theorem actual_twisted_tmul (M : Coh R) (r a : R) (x : stage k M 0) :
    twisted k R (stage k M 0) r (letter k a ⊗ₜ[k] x) =
      letter k (r*a) ⊗ₜ[k] x - letter k r ⊗ₜ[k] (a • x) :=
  twisted_tmul k R (stage k M 0) r a x

end Actual

#print axioms decode_encode
#print axioms encode_decode
#print axioms twisted_tmul
#print axioms transportedModule
#print axioms actual_twisted_tmul

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaKernel
end
