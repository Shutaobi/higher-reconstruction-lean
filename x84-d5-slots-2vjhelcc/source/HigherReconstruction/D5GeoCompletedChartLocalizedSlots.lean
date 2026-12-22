import HigherReconstruction.D5GeoCechRestrictions
import Mathlib.RingTheory.Localization.BaseChange

/-! The two products in the actual localized ordered affine Čech cover.
The termwise comparisons are the projective End base changes
`ChartLift.chartEndAlg`, not arbitrary replacements for global sections.
The finite-product argument specializes the proof of `IsBaseChange.pi`
from Mathlib's `RingTheory.TensorProduct.IsBaseChangePi`. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.LocalizedCover
open scoped BigOperators TensorProduct
universe u
variable {R : Type u} [CommRing R] (S : Submonoid R) {m : ℕ}
variable {E T : Finset (Fin m) → Type u}
    [∀ s, Ring (E s)] [∀ s, Algebra R (E s)]
    [∀ s, Ring (T s)] [∀ s, Algebra R (T s)]
    [∀ s, Algebra (Localization S) (T s)]
    [∀ s, IsScalarTower R (Localization S) (T s)]
variable (β : ∀ s, (Localization S ⊗[R] E s) ≃ₐ[Localization S] T s)

def term (s : Finset (Fin m)) : E s →ₐ[R] T s :=
  ((β s).restrictScalars R).toAlgHom.comp Algebra.TensorProduct.includeRight

def slots (n : ℕ) : Slots E n →ₐ[R] Slots T n :=
  Pi.algHom R (fun s : Intersection m n => T s.val)
    (fun s => (term S β s.val).comp
      (Pi.evalAlgHom R (fun t : Intersection m n => E t.val) s))

theorem slots_localized (n : ℕ) :
    IsLocalizedModule S (slots S β n).toLinearMap := by
  classical
  apply (isLocalizedModule_iff_isBaseChange S (Localization S) _).mpr
  refine IsBaseChange.of_equiv
    (TensorProduct.piRight R (Localization S) (Localization S)
        (fun s : Intersection m n => E s.val) ≪≫ₗ
      LinearEquiv.piCongrRight (fun s : Intersection m n => (β s.val).toLinearEquiv)) ?_
  intro x
  funext s
  rfl

theorem signed_slots (r : Restrictions (B:=R) E) (r' : Restrictions (B:=R) T)
    (cond : ∀ s (i : Face s) (x : E (s.erase i.val)),
      term S β s (r s i x) = r' s i (term S β (s.erase i.val) x))
    (n : ℕ) (x : Slots E n) :
    slots S β (n+1) (delta r n x) = delta r' n (slots S β n x) := by
  funext s
  change term S β s.val (delta r n x s) = delta r' n (slots S β n x) s
  rw [delta_apply, delta_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, cond] <;> rfl

variable {P Q : Type u} [Ring P] [Algebra R P] [AddCommGroup Q] [Module R Q]

/-- `e₀` is the finite-product read on completed Čech degree zero. -/
def degreeZero (e₀ : P ≃ₐ[R] Slots E 0) : P →ₐ[R] Slots T 0 :=
  (slots S β 0).comp e₀.toAlgHom

/-- `e₁` is the finite-product read on completed Čech degree one. -/
def degreeOne (e₁ : Q ≃ₗ[R] Slots E 1) : Q →ₗ[R] Slots T 1 :=
  (slots S β 1).toLinearMap.comp e₁.toLinearMap

theorem degree_zero_localized (e₀ : P ≃ₐ[R] Slots E 0) :
    IsLocalizedModule S (degreeZero S β e₀).toLinearMap := by
  letI := slots_localized S β 0
  change IsLocalizedModule S ((slots S β 0).toLinearMap.comp e₀.toLinearEquiv.toLinearMap)
  infer_instance

theorem degree_one_localized (e₁ : Q ≃ₗ[R] Slots E 1) :
    IsLocalizedModule S (degreeOne S β e₁) := by
  letI := slots_localized S β 1
  unfold degreeOne
  infer_instance

theorem signed_degree_square (r : Restrictions (B:=R) E) (r' : Restrictions (B:=R) T)
    (cond : ∀ s (i : Face s) (x : E (s.erase i.val)),
      term S β s (r s i x) = r' s i (term S β (s.erase i.val) x))
    (e₀ : P ≃ₐ[R] Slots E 0) (e₁ : Q ≃ₗ[R] Slots E 1) (d : P →ₗ[R] Q)
    (old : ∀ x, e₁ (d x) = delta r 0 (e₀ x)) (x : P) :
    degreeOne S β e₁ (d x) = delta r' 0 (degreeZero S β e₀ x) := by
  change slots S β 1 (e₁ (d x)) = delta r' 0 (slots S β 0 (e₀ x))
  exact (congrArg (fun t => slots S β 1 t) (old x)).trans
    (signed_slots S β r r' cond 0 (e₀ x))

/-- The localized mark is exactly the read of the original selected
projector, not an idempotent chosen after forming the kernel. -/
theorem original_mark_read (e₀ : P ≃ₐ[R] Slots E 0) (e : P) (j : Intersection m 0) :
    degreeZero S β e₀ e j = β j.val ((1 : Localization S) ⊗ₜ[R] (e₀ e j)) := rfl

#print axioms slots_localized
#print axioms signed_slots
#print axioms degree_zero_localized
#print axioms degree_one_localized
#print axioms signed_degree_square
#print axioms original_mark_read
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.LocalizedCover
