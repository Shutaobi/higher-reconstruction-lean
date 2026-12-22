import HigherReconstruction.PCQuotients
import HigherReconstruction.CompletedBarAdicTower
import HigherReconstruction.CompletedBarBirthLimit
import HigherReconstruction.CompletedBarProductTensor

/-!
# Finite rectangular reductions of the two factors

P has product coordinates E : P ≃ₗ[R] A → R. At level n we see only
labels of birth ≤ n, and we reduce them modulo I^n. In the right factor
M we reduce modulo I^n M. The corresponding ordinary quotient tensor is
a finite array of M/I^n M, by tensoring the finite product, NOT by
commuting an arbitrary product with completion.
-/
noncomputable section
namespace HigherReconstruction.PCTensor
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.CompletedBarProductTensor
open scoped TensorProduct Pointwise
universe u
variable {R P A : Type u} [CommRing R] [AddCommGroup P] [Module R P]
variable (I : Ideal R) (E : P ≃ₗ[R] (A → R)) (b : A → ℕ)
variable (M : Type u) [AddCommGroup M] [Module R M]

def visible (n : ℕ) : P →ₗ[R] Seen b n → RingQuot R I n :=
  LinearMap.pi (fun c => (I ^ n : Ideal R).mkQ.comp ((LinearMap.proj c.val).comp E.toLinearMap))

theorem visible_apply (n : ℕ) (x : P) (c : Seen b n) :
    visible I E b n x c = Ideal.Quotient.mk (I ^ n) (E x c.val) := rfl

theorem visible_surj (n : ℕ) : Function.Surjective (visible I E b n) := by
  classical
  intro y
  choose v hv using fun c => Ideal.Quotient.mk_surjective (y c)
  let r : A → R := fun a => if h : b a ≤ n then v ⟨a,h⟩ else 0
  refine ⟨E.symm r,funext fun c => ?_⟩
  rw [visible_apply,LinearEquiv.apply_symm_apply]
  exact (congrArg (Ideal.Quotient.mk (I ^ n)) (dif_pos c.property)).trans (hv c)

theorem visible_ker (n : ℕ) (x : P) : x ∈ LinearMap.ker (visible I E b n) ↔
    ∀ c : Seen b n, E x c.val ∈ (I ^ n : Ideal R) := by
  rw [LinearMap.mem_ker,funext_iff]
  exact forall_congr' fun c => Ideal.Quotient.eq_zero_iff_mem

def prodBasis : Basis R P where
  atLevel n := LinearMap.ker (visible I E b n)
  anti := by
    intro m n h x hx
    rw [visible_ker] at hx ⊢
    exact fun c => Ideal.pow_le_pow_right h (hx (embed b h c))

def adicBasis : Basis R M where
  atLevel n := ModulePower R M I n
  anti := fun _ _ h => Submodule.pow_smul_top_le I M h

abbrev square (n : ℕ) := diag (prodBasis I E b) (adicBasis I M) n

/-- I^n kills the actual M/I^n M, including when n = 0. -/
theorem killed (n : ℕ) : (I ^ n • ⊤ : Submodule R (ModuleQuot R M I n)) = ⊥ := by
  apply Submodule.le_annihilator_iff.mp
  intro r hr
  apply Submodule.mem_annihilator.mpr
  intro x _
  obtain ⟨m,rfl⟩ := (ModulePower R M I n).mkQ_surjective x
  rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul hr (Submodule.mem_top : m ∈ (⊤ : Submodule R M))

def residualAction (n : ℕ) :
    RingQuot R I n →ₗ[R] ModuleQuot R M I n →ₗ[R] ModuleQuot R M I n :=
  (I ^ n : Ideal R).liftQ (LinearMap.lsmul R _) (by
    intro r hr
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext; intro m
    exact Submodule.mem_annihilator.mp ((Submodule.le_annihilator_iff.mpr (killed I M n)) hr)
      m (Submodule.mem_top))

def residueMul (n : ℕ) :
    ModuleQuot R M I n ⊗[R] RingQuot R I n →ₗ[R] ModuleQuot R M I n :=
  TensorProduct.lift (residualAction I M n).flip

theorem residueMul_apply (n : ℕ) (x : ModuleQuot R M I n) (r : R) :
    residueMul I M n (x ⊗ₜ[R] Ideal.Quotient.mk (I ^ n) r) = r • x := rfl

def residueTensor (n : ℕ) :
    ModuleQuot R M I n ⊗[R] RingQuot R I n ≃ₗ[R] ModuleQuot R M I n := by
  let f := (TensorProduct.mk R (ModuleQuot R M I n) (RingQuot R I n)).flip 1
  refine LinearEquiv.ofLinear (residueMul I M n) f ?_ ?_
  · apply LinearMap.ext; intro x
    exact (residueMul_apply I M n x 1).trans (one_smul _ _)
  · apply TensorProduct.ext'; intro x y
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.comp_apply,residueMul_apply,LinearMap.id_apply]
    change (r • x) ⊗ₜ[R] (1 : RingQuot R I n) = _
    rw [TensorProduct.smul_tmul]
    congr 1
    exact (Submodule.Quotient.mk_smul (I ^ n : Ideal R) r 1).symm.trans
      (congrArg (Ideal.Quotient.mk (I ^ n)) (mul_one r))

theorem residueTensor_apply (n : ℕ) (x : ModuleQuot R M I n) (r : R) :
    residueTensor I M n (x ⊗ₜ[R] Ideal.Quotient.mk (I ^ n) r) = r • x :=
  residueMul_apply I M n x r

variable [∀ n, Finite (Seen b n)]

def squareEquiv (n : ℕ) :
    Jet (square I E b M n) ≃ₗ[R] Seen b n → ModuleQuot R M I n := by
  classical
  letI := Fintype.ofFinite (Seen b n)
  exact TensorProduct.congr ((visible I E b n).quotKerEquivOfSurjective (visible_surj I E b n))
      (LinearEquiv.refl R (ModuleQuot R M I n)) ≪≫ₗ
    TensorProduct.comm R _ _ ≪≫ₗ
    TensorProduct.piRight R R _ (fun _ : Seen b n => RingQuot R I n) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ => residueTensor I M n)

theorem squareEquiv_tmul (n : ℕ) (x : P) (y : M) (c : Seen b n) :
    squareEquiv I E b M n (proj (square I E b M n) (x ⊗ₜ[R] y)) c =
      (ModulePower R M I n).mkQ (E x c.val • y) := by
  rw [map_smul]
  exact residueTensor_apply I M n ((ModulePower R M I n).mkQ y) (E x c.val)
  
#print axioms visible_surj
#print axioms prodBasis
#print axioms killed
#print axioms squareEquiv_tmul
end HigherReconstruction.PCTensor

