import HigherReconstruction.PCFiniteJets
import HigherReconstruction.CompletedBarFiniteAdic

/-!
# Canonical comparison from the algebraic to the completed tensor

The source P ⊗ M is calculated using finite presentation of M. The target
uses all open quotient pairs, with no finite presentation built into it.
Comparison is proved on ordinary tensors, then lifted by cofinality. At
no point is the target *defined* by transporting along the comparison.
-/
noncomputable section
namespace HigherReconstruction.PCTensor
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.CompletedBarProductTensor
open HigherReconstruction.CompletedBarFiniteAdic
open scoped TensorProduct Pointwise
universe u
variable {R P A : Type u} [CommRing R] [AddCommGroup P] [Module R P]
variable (I : Ideal R) (E : P ≃ₗ[R] (A → R)) (b : A → ℕ)
variable (M : Type u) [AddCommGroup M] [Module R M]

def mStep (n : ℕ) : ModuleQuot R M I (n+1) →ₗ[R] ModuleQuot R M I n :=
  Submodule.factorPow I M (Nat.le_succ n)

abbrev ArrayLimit := arrays (mStep I M) b
abbrev Finished := Completed (prodBasis I E b) (adicBasis I M)
abbrev completion := canonical (prodBasis I E b) (adicBasis I M)

def coefficient [IsAdicComplete I M] : M ≃ₗ[R] sequences (mStep I M) :=
  completeAugmentation R R M I

def allArrays [IsAdicComplete I M] : (A → M) ≃ₗ[R] ArrayLimit I b M :=
  LinearEquiv.piCongrRight (fun _ => coefficient I M) ≪≫ₗ (exchange (mStep I M) b).symm

theorem allArrays_at [IsAdicComplete I M] (g : A → M) (n : ℕ) (c : Seen b n) :
    (allArrays I b M g).val n c = (ModulePower R M I n).mkQ (g c.val) := rfl

section Algebraic
variable [Module.FinitePresentation R M]

def ordinary : P ⊗[R] M ≃ₗ[R] A → M :=
  TensorProduct.congr E (LinearEquiv.refl R M) ≪≫ₗ scalarEquivLeft R A

theorem ordinary_tmul (x : P) (y : M) (c : A) :
    ordinary E M (x ⊗ₜ[R] y) c = E x c • y := rfl

variable [∀ n, Finite (Seen b n)]

theorem squareEquiv_proj (z : P ⊗[R] M) (n : ℕ) (c : Seen b n) :
    squareEquiv I E b M n (proj (square I E b M n) z) c =
      (ModulePower R M I n).mkQ (ordinary E M z c.val) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => exact squareEquiv_tmul I E b M n x y c
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]

def completedArrays : Finished I E b M →ₗ[R] ArrayLimit I b M where
  toFun z := ⟨fun n => squareEquiv I E b M n (z.val (square I E b M n)), by
    intro n c
    obtain ⟨x,h,h'⟩ := pair_lift _ _ z (square I E b M n) (square I E b M (n+1))
    change mStep I M n (squareEquiv I E b M (n+1) (z.val _) _) =
      squareEquiv I E b M n (z.val _) c
    rw [← h,← h',squareEquiv_proj,squareEquiv_proj]
    rfl⟩
  map_add' x y := Subtype.ext (funext fun n => map_add (squareEquiv I E b M n)
    (x.val (square I E b M n)) (y.val (square I E b M n)))
  map_smul' c x := Subtype.ext (funext fun n => map_smul (squareEquiv I E b M n)
    c (x.val (square I E b M n)))

theorem completedArrays_injective : Function.Injective (completedArrays I E b M) := by
  intro x y h
  apply ext_diag
  intro n
  apply (squareEquiv I E b M n).injective
  exact congrArg (fun q : ArrayLimit I b M => q.val n) h

variable [IsAdicComplete I M]

theorem completedArrays_eq (z : P ⊗[R] M) :
    completedArrays I E b M (completion I E b M z) = allArrays I b M (ordinary E M z) := by
  apply Subtype.ext; funext n c
  exact squareEquiv_proj I E b M z n c

theorem completion_bijective : Function.Bijective (completion I E b M) := by
  constructor
  · intro x y h
    apply (ordinary E M).injective
    apply (allArrays I b M).injective
    rw [← completedArrays_eq,← completedArrays_eq,h]
  · intro y
    obtain ⟨z,hz⟩ := (allArrays I b M).surjective (completedArrays I E b M y)
    obtain ⟨x,hx⟩ := (ordinary E M).surjective z
    exact ⟨x,completedArrays_injective I E b M ((completedArrays_eq I E b M x).trans
      ((congrArg (allArrays I b M) hx).trans hz))⟩

def completionEquiv : P ⊗[R] M ≃ₗ[R] Finished I E b M :=
  LinearEquiv.ofBijective _ (completion_bijective I E b M)

def productEquiv : Finished I E b M ≃ₗ[R] A → M :=
  (completionEquiv I E b M).symm ≪≫ₗ ordinary E M

theorem productEquiv_canonical (x : P ⊗[R] M) :
    productEquiv I E b M (completion I E b M x) = ordinary E M x :=
  congrArg (ordinary E M) ((completionEquiv I E b M).symm_apply_apply x)

end Algebraic

theorem finite_comparison [IsNoetherianRing R] [Module.Finite R M] [IsAdicComplete I R]
    [∀ n, Finite (Seen b n)] (hI : I ≤ Ideal.jacobson ⊥) :
    Function.Bijective (completion I E b M) := by
  letI := Module.finitePresentation_of_finite R M
  letI := finite_complete I M hI
  exact completion_bijective I E b M

#print axioms allArrays
#print axioms squareEquiv_proj
#print axioms completedArrays_eq
#print axioms completion_bijective
#print axioms productEquiv_canonical
#print axioms finite_comparison
end HigherReconstruction.PCTensor

