import HigherReconstruction.HHBarElevQuasi
import HigherReconstruction.HHBarCharSquare
import HigherReconstruction.DiagonalDGA
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! From literal cochain dg algebras to suspended arrays without
introducing a square-zero hypothesis. The underlying degree is n;
the corresponding support is in suspended degree n−1. -/

open DiagonalDGA DiagonalWeights
structure Presented (B : DiagonalDGA.Algebra k) (g : A → ℤ)
    (m : List A → Letters k A) where
  frame : ∀ n : ℤ, Fiber k g (n-1) ≃ₗ[k] B.c.X n
  d : ∀ n x, ((frame (n+1)).symm (B.c.d n x)).val =
    unary m ((frame n).symm x).val
  mul : ∀ {p q n : ℤ} (e : p+q=n) x y,
    ((frame n).symm (koszulSign k (p-1) • B.m e x y)).val =
      taylor m (letter ((frame p).symm x).val * letter ((frame q).symm y).val)
  zero : m [] = 0
  higher : ∀ w : List A, 2 < w.length → m w = 0

namespace Presented
variable {B : DiagonalDGA.Algebra k} {m : List A → Letters k A}
    (E : Presented B g m)

def prod (g : A → ℤ) (m : List A → Letters k A) :
    Letters k A →ₗ[k] Letters k A →ₗ[k] Letters k A :=
  (((LinearMap.mul k (Words k A)).compl₁₂ letter letter).compr₂ (taylor m)).comp (parityLetter g)

def code (n : ℤ) : B.c.X n →ₗ[k] Letters k A :=
  (Fiber k g (n-1)).subtype.comp (E.frame n).symm.toLinearMap

theorem weights (x : B.c.X n) : E.code n x ∈ Fiber k g (n-1) :=
  ((E.frame n).symm x).property

theorem lift_basis (i : A) : ∃ x : B.c.X (g i+1),
    E.code (g i+1) x = Finsupp.single i 1 := by
  have hm : Finsupp.single i (1:k) ∈ Fiber k g (g i+1-1) := by
    rw [add_sub_cancel_right]
    exact Finsupp.single_mem_supported k _ (show g i = g i from rfl)
  refine ⟨E.frame _ ⟨_,hm⟩,?_⟩
  simp [code]

theorem through (x : Letters k A) (P : Letters k A → Prop)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (scale : ∀ r : k, ∀ x, P x → P (r • x))
    (one : ∀ n (v : B.c.X n), P (E.code n v)) : P x := by
  let S : Submodule k (Letters k A) := {
    carrier := {u | P u}
    zero_mem' := zero
    add_mem' := fun {u v} hu hv => add u v hu hv
    smul_mem' := fun r u hu => scale r u hu }
  change x ∈ S
  rw [← Finsupp.sum_single x]
  apply S.sum_mem
  intro a _
  obtain ⟨v,hv⟩ := E.lift_basis a
  have hm : Finsupp.single a 1 ∈ S := hv ▸ one _ v
  simpa using S.smul_mem (x a) hm

theorem diff_code (x : B.c.X n) : unary m (E.code n x) = E.code (n+1) (B.c.d n x) :=
  (E.d n x).symm

theorem prod_code (e : p+q=n) (x : B.c.X p) (y : B.c.X q) :
    prod g m (E.code p x) (E.code q y) = E.code n (B.m e x y) := by
  change taylor m (letter (parityLetter g (E.code p x)) * letter (E.code q y)) = _
  have h : E.code n (koszulSign k (p-1) • B.m e x y) =
      taylor m (letter (E.code p x) * letter (E.code q y)) := E.mul e x y
  rw [parityLetter_grade g (p-1) _ (fiber_iff.mp (E.weights x)),map_smul,smul_mul_assoc,
    map_smul,← h,map_smul,smul_smul,sign_square,one_smul]

end Presented
#print axioms Presented.prod_code
#print axioms Presented.through
end HigherReconstruction.Characteristic.Unfold
